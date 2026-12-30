#!/usr/bin/env node
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawn } from "node:child_process";

import http from "node:http";
import { once } from "node:events";
const args = process.argv.slice(2);
if (!args.length) throw Error("usage: webgpu.mjs CASE | webgpu.mjs SCRATCH CASE...");
const [scratch, ...cases] = args.length === 1 ? [os.tmpdir(), ...args] : args;
fs.mkdirSync(scratch, { recursive: true });
async function replay(fixture) {
  const words = (name) => {
    const bytes = fs.readFileSync(path.join(fixture, name));
    if (!bytes.length || bytes.length % 4)
      throw Error(`${name} must contain whole u32 words`);
    return bytes;
  };
  const input = words("input.bin");
  const expected = words("expected.bin");
  if (input.length !== expected.length)
    throw Error("input and expected buffer sizes differ");
  const wordCount = input.length / 4;
  const depth = Math.log2(wordCount);
  const steps = fs
    .readFileSync(path.join(fixture, "manifest.txt"), "utf8")
    .split(/\n/)
    .filter((line) => line.trim())
    .map((line, step) => {
      const fields = line.trim().split(/\s+/);
      const [index, groups] = fields.map(Number);
      if (
        fields.length !== 2 ||
        fields.some((field) => !/^\d+$/.test(field)) ||
        index !== step ||
        !groups ||
        wordCount % groups
      )
        throw Error(`invalid manifest row: ${line}`);
      return {
        index,
        groups,
        code: fs.readFileSync(path.join(fixture, `${index}.wgsl`), "utf8"),
        params: words(`${index}.params`).toString("base64"),
      };
    });
  if (depth < 1 || depth !== steps.length)
    throw Error("manifest must cover every doubling step for the padded input");
  const payload = {
    steps,
    input: input.toString("base64"),
    expected: expected.toString("base64"),
  };
  const page = `<!doctype html><meta charset="utf-8"><pre id="result">starting</pre><script type="module">
const payload = ${JSON.stringify(payload)};
const dec = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));
const result = document.querySelector('#result');
try {
  if (!navigator.gpu) throw Error('navigator.gpu unavailable');
  const adapter = await navigator.gpu.requestAdapter({powerPreference:'high-performance'});
  if (!adapter) throw Error('no WebGPU adapter');
  const device = await adapter.requestDevice();
  device.pushErrorScope('validation');
  const input = dec(payload.input), expected = dec(payload.expected);
  const usage = GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST;
  let src = device.createBuffer({size: input.byteLength, usage, mappedAtCreation: true});
  new Uint8Array(src.getMappedRange()).set(input); src.unmap();
  let dst = device.createBuffer({size: input.byteLength, usage});
  for (const step of payload.steps) {
    const module = device.createShaderModule({code: step.code});
    const info = await module.getCompilationInfo();
    const errors = info.messages.filter(m => m.type === 'error');
    if (errors.length) throw Error('step '+step.index+' WGSL: '+errors.map(e=>e.message).join('; '));
    const paramsBytes = dec(step.params);
    const params = device.createBuffer({size: paramsBytes.byteLength, usage: GPUBufferUsage.STORAGE, mappedAtCreation:true});
    new Uint8Array(params.getMappedRange()).set(paramsBytes); params.unmap();
    const pipeline = await device.createComputePipelineAsync({layout:'auto', compute:{module, entryPoint:'scan_step'}});
    const group = device.createBindGroup({layout:pipeline.getBindGroupLayout(0), entries:[
      {binding:0,resource:{buffer:src}}, {binding:1,resource:{buffer:dst}}, {binding:2,resource:{buffer:params}},
    ]});
    const encoder = device.createCommandEncoder(); const pass = encoder.beginComputePass();
    pass.setPipeline(pipeline); pass.setBindGroup(0,group); pass.dispatchWorkgroups(step.groups); pass.end();
    device.queue.submit([encoder.finish()]); await device.queue.onSubmittedWorkDone();
    [src,dst] = [dst,src];
  }
  const read = device.createBuffer({size:expected.byteLength,usage:GPUBufferUsage.COPY_DST|GPUBufferUsage.MAP_READ});
  const encoder=device.createCommandEncoder(); encoder.copyBufferToBuffer(src,0,read,0,expected.byteLength); device.queue.submit([encoder.finish()]);
  await read.mapAsync(GPUMapMode.READ);
  const actual=new Uint8Array(read.getMappedRange()).slice(); read.unmap();
  const validationError = await device.popErrorScope();
  if (validationError) throw Error(validationError.message);
  const a = new DataView(actual.buffer), e = new DataView(expected.buffer);
  const mismatches = [];
  let mismatchCount = 0;
  for (let offset = 0; offset < a.byteLength; offset += 4) {
    const got = a.getUint32(offset, true), wanted = e.getUint32(offset, true);
    if (got === wanted) continue;
    mismatchCount++;
    if (mismatches.length < 12) mismatches.push({word:offset/4, actual:got, expected:wanted});
  }
  const actualBytes = btoa(Array.from(actual, byte => String.fromCharCode(byte)).join(''));
  result.textContent=JSON.stringify({status:mismatchCount?'mismatch':'pass',adapter:adapter.info?.description||adapter.info?.vendor,architecture:adapter.info?.architecture, fallback:adapter.info?.isFallbackAdapter,words:a.byteLength/4,dispatches:payload.steps.length,mismatchCount,mismatches,actualBytes});
} catch (error) { result.textContent=JSON.stringify({status:'error',error:String(error),stack:error?.stack||''}); }
await fetch("/result", {method:"POST", body:result.textContent});
</script>`;
  let done;
  const finished = new Promise((resolve) => {
    done = resolve;
  });
  const server = http.createServer((req, res) => {
    if (req.method === "POST" && req.url === "/result") {
      let data = "";
      req.setEncoding("utf8");
      req.on("data", (part) => {
        data += part;
      });
      req.on("end", () => {
        res.end();
        done(data);
      });
    } else if (req.url === "/") {
      res.setHeader("Content-Type", "text/html");
      res.end(page);
    } else {
      res.writeHead(404).end();
    }
  });
  server.listen(0, "127.0.0.1");
  await once(server, "listening");
  const profile = fs.mkdtempSync(path.join(scratch, "profile-"));
  const child = spawn(
    process.env.CHROMIUM || "chromium",
    [
      "--headless=new",
      "--enable-unsafe-webgpu",
      "--enable-features=Vulkan",
      ...(process.env.REQUIRE_DISCRETE_GPU
        ? ["--use-angle=vulkan", "--disable-vulkan-surface"]
        : []),
      "--disable-background-networking",
      "--user-data-dir=" + profile,
      "http://127.0.0.1:" + server.address().port + "/",
    ],
    { stdio: ["ignore", "ignore", "inherit"] },
  );
  const exit = once(child, "exit");
  const timer = setTimeout(() => done('{"status":"timeout"}'), 25000);
  try {
    const message = await Promise.race([
      finished,
      exit.then(([code]) =>
        JSON.stringify({ status: "early browser exit", code }),
      ),
    ]);
    const { actualBytes, ...result } = JSON.parse(message);
    if (result.status === "pass" || result.status === "mismatch") {
      const actual = Buffer.from(actualBytes, "base64");
      if (actual.length !== input.length)
        throw Error("WebGPU readback byte length mismatch");
      fs.writeFileSync(path.join(fixture, "actual.bin"), actual);
    }
    console.log(JSON.stringify(result));
    if (result.status !== "pass") throw Error("WebGPU replay failed");
    if (process.env.REQUIRE_DISCRETE_GPU && result.fallback !== false)
      throw Error("WebGPU replay requires a non-fallback adapter");
  } finally {
    clearTimeout(timer);
    server.close();
    server.closeAllConnections();
    if (child.exitCode === null) child.kill();
    await exit;
  }
}
for (const fixture of cases) await replay(fixture);
