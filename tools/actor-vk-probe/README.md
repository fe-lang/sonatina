# Replaying the ordered scan

From the Sonatina repository root, use Cargo to generate a fixture in a new
directory. It needs no Fe checkout or prebuilt shader files.

```sh
work=$(mktemp -d)
fixture="$work/scan"
cargo run --locked -p sonatina-codegen --features shader-backend --example scan_probe -- \
  --demo "$fixture"
```

The eight input words are IDs for permutations of three points. The first
word is the identity. Composition is associative and order-sensitive. Three
dispatches compute the inclusive prefixes, with four lanes per workgroup.
The example writes the composition table for each dispatch and computes the
expected prefixes by composing the permutations serially on the CPU.

Each runner writes the device readback to `actual.bin` in the fixture
directory and checks it against `expected.bin`. A mismatch still writes the
readback and exits with an error. A successful demo matches eight words
after three dispatches.

## Vulkan

A Vulkan 1.2 loader and a compute-capable driver are required. The runner
selects a CPU Vulkan device by default, such as Mesa lavapipe. Set
`REQUIRE_DISCRETE_GPU=1` to select a discrete GPU. The device name and type
are printed with the result.

```sh
cargo run --locked --manifest-path tools/actor-vk-probe/Cargo.toml -- "$fixture"
```

If the Vulkan loader is installed outside the system's library search path,
add its directory to `LD_LIBRARY_PATH`.

## WebGPU

Use Node.js and a recent Chromium with WebGPU available in headless mode.
Set `CHROMIUM` if the executable is named differently or outside your
`PATH`. The runner serves the fixture over loopback and reports the browser's
adapter and fallback status. For WebGPU, `REQUIRE_DISCRETE_GPU=1` requires the
browser to report a non-fallback adapter. The browser does not expose whether
that adapter is discrete.

```sh
tools/actor-vk-probe/webgpu.mjs "$fixture"
```

The browser profile goes in the system's temporary directory. To choose
where profiles are created or to replay several fixtures in one command,
use `node tools/actor-vk-probe/webgpu.mjs SCRATCH DIRECTORY...`.

## CUDA

On Linux, use a C++17 compiler and an NVIDIA driver with `libcuda.so.1`.
The generated IR uses opaque pointers. Use an LLVM `llc` with opaque pointers
enabled by default and the NVPTX target. The replay passed with LLVM 20.1.8,
21.1.8 and 22.1.8.

Set `LLC` to select a particular executable, for example `LLC=llc-20`.
Otherwise the command uses `llc` on the path. Choose an LLVM `-mcpu` target
supported by your GPU and driver. This example uses `sm_75`.

```sh
for ir in "$fixture"/*.ll; do
  "${LLC:-llc}" -march=nvptx64 -mcpu=sm_75 "$ir" -o "${ir%.ll}.ptx" || exit
done
c++ -std=c++17 -O2 tools/actor-vk-probe/cuda.cpp -ldl -o "$work/cuda-probe"
"$work/cuda-probe" "$fixture"
```

The CUDA runner checks launch dimensions before opening the driver. A
successful replay also prints the device name and the number of words and
dispatches that matched.

The demo matched all eight words on an RTX 5090 with both CUDA and Vulkan,
on Mesa lavapipe with Vulkan, and on Chromium SwiftShader with WebGPU.
Changing one expected word made each runner report a mismatch.

## Using an existing input

`scan_probe DIRECTORY LANES MONOID_ORDER PADDED_SIZE` still generates the
shaders and dispatch manifest in an existing directory. Use a fresh directory
for each case and supply its matching fixture files as little-endian 32-bit
words. The example leaves these files to the caller in this mode.

- `input.bin` holds `PADDED_SIZE` element IDs, where `PADDED_SIZE` is a
  power of two. Place the identity element's ID in slot zero. Any valid
  element ID can represent the identity in the composition table.
- `expected.bin` holds the same number of inclusive prefix IDs.
- `N.params` holds the row-major composition table for the dispatch named
  `N` in `manifest.txt`. The entry at `left * MONOID_ORDER + right` is the
  composition of the two IDs in that order.
