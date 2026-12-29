use ash::{util, vk, Device, Entry};
use std::{env, error::Error, fs, io::Cursor, path::Path, ptr, slice};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn words(path: &Path) -> Result<Vec<u8>> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if bytes.is_empty() || bytes.len() % 4 != 0 {
        return Err(format!("{} must contain whole u32 words", path.display()).into());
    }
    Ok(bytes)
}

struct Buffer {
    buffer: vk::Buffer,
    memory: vk::DeviceMemory,
    size: u64,
}

impl Buffer {
    unsafe fn new(device: &Device, types: &[vk::MemoryType], bytes: &[u8]) -> Result<Self> {
        let size = bytes.len() as u64;
        let buffer = device.create_buffer(
            &vk::BufferCreateInfo::default()
                .size(size)
                .usage(vk::BufferUsageFlags::STORAGE_BUFFER)
                .sharing_mode(vk::SharingMode::EXCLUSIVE),
            None,
        )?;
        let requirements = device.get_buffer_memory_requirements(buffer);
        let flags = vk::MemoryPropertyFlags::HOST_VISIBLE | vk::MemoryPropertyFlags::HOST_COHERENT;
        let index = types
            .iter()
            .enumerate()
            .position(|(i, t)| {
                requirements.memory_type_bits & (1 << i) != 0 && t.property_flags.contains(flags)
            })
            .ok_or("no host-visible coherent storage buffer memory")?;
        let memory = device.allocate_memory(
            &vk::MemoryAllocateInfo::default()
                .allocation_size(requirements.size)
                .memory_type_index(index as u32),
            None,
        )?;
        device.bind_buffer_memory(buffer, memory, 0)?;
        let mapped = device.map_memory(memory, 0, size, vk::MemoryMapFlags::empty())?;
        ptr::copy_nonoverlapping(bytes.as_ptr(), mapped.cast(), bytes.len());
        device.unmap_memory(memory);
        Ok(Self {
            buffer,
            memory,
            size,
        })
    }

    fn descriptor(&self) -> vk::DescriptorBufferInfo {
        vk::DescriptorBufferInfo::default()
            .buffer(self.buffer)
            .range(self.size)
    }

    unsafe fn destroy(self, device: &Device) {
        device.destroy_buffer(self.buffer, None);
        device.free_memory(self.memory, None);
    }
}

unsafe fn run(dir: &Path) -> Result<()> {
    let input = words(&dir.join("input.bin"))?;
    let expected = words(&dir.join("expected.bin"))?;
    if input.len() != expected.len() {
        return Err("input and expected buffer sizes differ".into());
    }
    let word_count = input.len() / 4;
    let manifest = fs::read_to_string(dir.join("manifest.txt"))?;
    let mut steps = Vec::new();
    for line in manifest.lines().filter(|line| !line.trim().is_empty()) {
        let fields: Vec<_> = line.split_whitespace().collect();
        let [index, groups] = fields.as_slice() else {
            return Err(format!("invalid manifest row: {line}").into());
        };
        let index: usize = index.parse()?;
        let groups: u32 = groups.parse()?;
        if index != steps.len() || groups == 0 || word_count % groups as usize != 0 {
            return Err(format!("invalid manifest row: {line}").into());
        }
        steps.push((index, groups));
    }
    if word_count < 2 || !word_count.is_power_of_two() || steps.len() != word_count.ilog2() as usize
    {
        return Err("manifest must cover every doubling step for the padded input".into());
    }
    let entry = Entry::load()?;
    let app = vk::ApplicationInfo::default().api_version(vk::API_VERSION_1_2);
    let instance = entry.create_instance(
        &vk::InstanceCreateInfo::default().application_info(&app),
        None,
    )?;
    let kind = if env::var_os("REQUIRE_DISCRETE_GPU").is_some() {
        vk::PhysicalDeviceType::DISCRETE_GPU
    } else {
        vk::PhysicalDeviceType::CPU
    };
    let physical = instance
        .enumerate_physical_devices()?
        .into_iter()
        .find(|p| instance.get_physical_device_properties(*p).device_type == kind)
        .ok_or("no Vulkan device of requested type")?;
    let props = instance.get_physical_device_properties(physical);
    eprintln!(
        "Vulkan device: {} ({:?})",
        props.device_name_as_c_str()?.to_string_lossy(),
        props.device_type,
    );
    let family = instance
        .get_physical_device_queue_family_properties(physical)
        .iter()
        .position(|q| q.queue_flags.contains(vk::QueueFlags::COMPUTE))
        .ok_or("no compute queue")? as u32;
    let queues = [vk::DeviceQueueCreateInfo::default()
        .queue_family_index(family)
        .queue_priorities(&[1.0])];
    let device = instance.create_device(
        physical,
        &vk::DeviceCreateInfo::default().queue_create_infos(&queues),
        None,
    )?;
    let queue = device.get_device_queue(family, 0);
    let mem = instance.get_physical_device_memory_properties(physical);
    let types = &mem.memory_types[..mem.memory_type_count as usize];
    let mut src = Buffer::new(&device, types, &input)?;
    let mut dst = Buffer::new(&device, types, &vec![0; input.len()])?;
    let bindings = [0, 1, 2].map(|n| {
        vk::DescriptorSetLayoutBinding::default()
            .binding(n)
            .descriptor_type(vk::DescriptorType::STORAGE_BUFFER)
            .descriptor_count(1)
            .stage_flags(vk::ShaderStageFlags::COMPUTE)
    });
    let layout = device.create_descriptor_set_layout(
        &vk::DescriptorSetLayoutCreateInfo::default().bindings(&bindings),
        None,
    )?;
    let layouts = [layout];
    let pipeline_layout = device.create_pipeline_layout(
        &vk::PipelineLayoutCreateInfo::default().set_layouts(&layouts),
        None,
    )?;
    let sizes = [vk::DescriptorPoolSize {
        ty: vk::DescriptorType::STORAGE_BUFFER,
        descriptor_count: 3,
    }];
    let pool = device.create_descriptor_pool(
        &vk::DescriptorPoolCreateInfo::default()
            .max_sets(1)
            .pool_sizes(&sizes),
        None,
    )?;
    let set = device.allocate_descriptor_sets(
        &vk::DescriptorSetAllocateInfo::default()
            .descriptor_pool(pool)
            .set_layouts(&layouts),
    )?[0];
    let cmd_pool = device.create_command_pool(
        &vk::CommandPoolCreateInfo::default().queue_family_index(family),
        None,
    )?;
    let cmds = device.allocate_command_buffers(
        &vk::CommandBufferAllocateInfo::default()
            .command_pool(cmd_pool)
            .level(vk::CommandBufferLevel::PRIMARY)
            .command_buffer_count(1),
    )?;
    let cmd = cmds[0];
    for &(index, groups) in &steps {
        if groups > props.limits.max_compute_work_group_count[0] {
            return Err(format!("step {index} exceeds device dispatch limit").into());
        }
        let params = Buffer::new(
            &device,
            types,
            &words(&dir.join(format!("{index}.params")))?,
        )?;
        let code = util::read_spv(&mut Cursor::new(fs::read(
            dir.join(format!("{index}.spv")),
        )?))?;
        let shader = device
            .create_shader_module(&vk::ShaderModuleCreateInfo::default().code(&code), None)?;
        let stage = vk::PipelineShaderStageCreateInfo::default()
            .stage(vk::ShaderStageFlags::COMPUTE)
            .module(shader)
            .name(c"scan_step");
        let pipeline = device
            .create_compute_pipelines(
                vk::PipelineCache::null(),
                &[vk::ComputePipelineCreateInfo::default()
                    .stage(stage)
                    .layout(pipeline_layout)],
                None,
            )
            .map_err(|(_, e)| format!("step {index} pipeline: {e}"))?[0];
        let infos = [src.descriptor(), dst.descriptor(), params.descriptor()];
        let writes = [0, 1, 2].map(|i| {
            vk::WriteDescriptorSet::default()
                .dst_set(set)
                .dst_binding(i as u32)
                .descriptor_type(vk::DescriptorType::STORAGE_BUFFER)
                .buffer_info(&infos[i..i + 1])
        });
        device.update_descriptor_sets(&writes, &[]);
        device.begin_command_buffer(cmd, &vk::CommandBufferBeginInfo::default())?;
        device.cmd_bind_pipeline(cmd, vk::PipelineBindPoint::COMPUTE, pipeline);
        device.cmd_bind_descriptor_sets(
            cmd,
            vk::PipelineBindPoint::COMPUTE,
            pipeline_layout,
            0,
            &[set],
            &[],
        );
        device.cmd_dispatch(cmd, groups, 1, 1);
        let barrier = vk::MemoryBarrier::default()
            .src_access_mask(vk::AccessFlags::SHADER_WRITE)
            .dst_access_mask(vk::AccessFlags::SHADER_READ | vk::AccessFlags::HOST_READ);
        device.cmd_pipeline_barrier(
            cmd,
            vk::PipelineStageFlags::COMPUTE_SHADER,
            vk::PipelineStageFlags::COMPUTE_SHADER | vk::PipelineStageFlags::HOST,
            vk::DependencyFlags::empty(),
            &[barrier],
            &[],
            &[],
        );
        device.end_command_buffer(cmd)?;
        device.queue_submit(
            queue,
            &[vk::SubmitInfo::default().command_buffers(&cmds)],
            vk::Fence::null(),
        )?;
        device.queue_wait_idle(queue)?;
        device.reset_command_pool(cmd_pool, vk::CommandPoolResetFlags::empty())?;
        device.destroy_pipeline(pipeline, None);
        device.destroy_shader_module(shader, None);
        params.destroy(&device);
        std::mem::swap(&mut src, &mut dst);
    }
    let mapped = device.map_memory(src.memory, 0, src.size, vk::MemoryMapFlags::empty())?;
    let result = slice::from_raw_parts(mapped.cast::<u8>(), expected.len());
    fs::write(dir.join("actual.bin"), result)?;
    let mismatch = result
        .chunks_exact(4)
        .zip(expected.chunks_exact(4))
        .enumerate()
        .find(|(_, (a, b))| a != b)
        .map(|(i, (a, b))| {
            (
                i,
                u32::from_le_bytes(a.try_into().unwrap()),
                u32::from_le_bytes(b.try_into().unwrap()),
            )
        });
    device.unmap_memory(src.memory);
    device.destroy_command_pool(cmd_pool, None);
    device.destroy_descriptor_pool(pool, None);
    device.destroy_pipeline_layout(pipeline_layout, None);
    device.destroy_descriptor_set_layout(layout, None);
    src.destroy(&device);
    dst.destroy(&device);
    device.destroy_device(None);
    instance.destroy_instance(None);
    let count = steps.len();
    if let Some((i, got, wanted)) = mismatch {
        return Err(format!("word {i} after {count} steps: got {got}, expected {wanted}").into());
    }
    println!(
        "All {} words matched after {count} dispatches.",
        expected.len() / 4
    );
    Ok(())
}

fn main() -> Result<()> {
    let dir = env::args_os()
        .nth(1)
        .ok_or("usage: actor-vk-probe DIRECTORY")?;
    unsafe { run(Path::new(&dir)) }
}
