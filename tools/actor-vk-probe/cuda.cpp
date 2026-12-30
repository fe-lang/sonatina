#include <cstdint>
#include <cstring>
#include <dlfcn.h>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using CUresult = int;
using CUdevice = int;
using CUcontext = struct CUctx_st *;
using CUmodule = struct CUmod_st *;
using CUfunction = struct CUfunc_st *;
using CUdeviceptr = unsigned long long;

struct Driver {
  void *lib = nullptr;
  CUresult (*init)(unsigned) = nullptr;
  CUresult (*device_get)(CUdevice *, int) = nullptr;
  CUresult (*device_name)(char *, int, CUdevice) = nullptr;
  CUresult (*ctx_create)(CUcontext *, unsigned, CUdevice) = nullptr;
  CUresult (*ctx_destroy)(CUcontext) = nullptr;
  CUresult (*ctx_synchronize)() = nullptr;
  CUresult (*mem_alloc)(CUdeviceptr *, size_t) = nullptr;
  CUresult (*mem_free)(CUdeviceptr) = nullptr;
  CUresult (*memcpy_htod)(CUdeviceptr, const void *, size_t) = nullptr;
  CUresult (*memcpy_dtoh)(void *, CUdeviceptr, size_t) = nullptr;
  CUresult (*module_load)(CUmodule *, const char *) = nullptr;
  CUresult (*module_unload)(CUmodule) = nullptr;
  CUresult (*module_function)(CUfunction *, CUmodule, const char *) = nullptr;
  CUresult (*launch)(CUfunction, unsigned, unsigned, unsigned, unsigned,
                     unsigned, unsigned, unsigned, void *, void **,
                     void **) = nullptr;
  ~Driver() {
    if (lib)
      dlclose(lib);
  }
  template <class T> void bind(T &f, const char *name) {
    f = reinterpret_cast<T>(dlsym(lib, name));
    if (!f)
      throw std::runtime_error(std::string("missing CUDA driver symbol ") +
                               name);
  }
  Driver() {
    lib = dlopen("/run/opengl-driver/lib/libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    if (!lib)
      lib = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    if (!lib) {
      const char *detail = dlerror();
      throw std::runtime_error(std::string("cannot load libcuda.so.1: ") +
                               (detail ? detail : "unknown dlopen error"));
    }
    bind(init, "cuInit");
    bind(device_get, "cuDeviceGet");
    bind(device_name, "cuDeviceGetName");
    bind(ctx_create, "cuCtxCreate_v2");
    bind(ctx_destroy, "cuCtxDestroy_v2");
    bind(ctx_synchronize, "cuCtxSynchronize");
    bind(mem_alloc, "cuMemAlloc_v2");
    bind(mem_free, "cuMemFree_v2");
    bind(memcpy_htod, "cuMemcpyHtoD_v2");
    bind(memcpy_dtoh, "cuMemcpyDtoH_v2");
    bind(module_load, "cuModuleLoadData");
    bind(module_unload, "cuModuleUnload");
    bind(module_function, "cuModuleGetFunction");
    bind(launch, "cuLaunchKernel");
  }
};

static void check(CUresult r, const char *what) {
  if (r)
    throw std::runtime_error(std::string(what) + " failed with CUDA status " +
                             std::to_string(r));
}
static std::vector<char> read(const std::string &path) {
  std::ifstream f(path, std::ios::binary);
  if (!f)
    throw std::runtime_error("cannot read " + path);
  return {std::istreambuf_iterator<char>(f), {}};
}

static void replay(Driver *driver, const std::string &dir) {
  auto input = read(dir + "/input.bin"), expected = read(dir + "/expected.bin");
  if (input.empty() || input.size() % 4 || expected.size() != input.size())
    throw std::runtime_error("bad input/expected dimensions in " + dir);
  std::ifstream mf(dir + "/manifest.txt");
  if (!mf)
    throw std::runtime_error("cannot read manifest in " + dir);
  std::vector<std::pair<unsigned, unsigned>> steps;
  for (std::string line; std::getline(mf, line);) {
    std::istringstream row(line);
    row >> std::ws;
    if (row.eof())
      continue;
    unsigned index, groups;
    std::string extra;
    if (!(row >> index >> groups) || (row >> extra) || index != steps.size())
      throw std::runtime_error("invalid manifest row: " + line);
    steps.emplace_back(index, groups);
  }
  const size_t words = input.size() / 4;
  size_t depth = 0;
  for (size_t n = words; n > 1; n >>= 1)
    ++depth;
  if (!mf.eof() || depth == 0 || (words & (words - 1)) || steps.size() != depth)
    throw std::runtime_error(
        "manifest must cover every doubling step for the padded input");
  for (auto [i, g] : steps) {
    if (!g || words % g || words / g > 1024)
      throw std::runtime_error("manifest width mismatch in " + dir);
    auto params = read(dir + "/" + std::to_string(i) + ".params");
    if (params.empty() || params.size() % 4)
      throw std::runtime_error("params must contain whole u32 words");
    const auto code = read(dir + "/" + std::to_string(i) + ".ptx");
    const std::string shape =
        ".reqntid " + std::to_string(words / g) + ", 1, 1";
    if (std::string(code.begin(), code.end()).find(shape) == std::string::npos)
      throw std::runtime_error("PTX workgroup size mismatch");
  }
  if (!driver) {
    std::cout << dir << " launch dimensions verified, " << steps.size()
              << " passes\n";
    return;
  }
  auto &d = *driver;
  CUdeviceptr a = 0, b = 0, p = 0;
  check(d.mem_alloc(&a, input.size()), "cuMemAlloc(input)");
  try {
    check(d.mem_alloc(&b, input.size()), "cuMemAlloc(output)");
    check(d.memcpy_htod(a, input.data(), input.size()), "cuMemcpyHtoD(input)");
    for (auto [i, g] : steps) {
      auto pbytes = read(dir + "/" + std::to_string(i) + ".params");
      if (p)
        check(d.mem_free(p), "cuMemFree(params)");
      check(d.mem_alloc(&p, pbytes.size()), "cuMemAlloc(params)");
      check(d.memcpy_htod(p, pbytes.data(), pbytes.size()),
            "cuMemcpyHtoD(params)");
      auto ptx = read(dir + "/" + std::to_string(i) + ".ptx");
      ptx.push_back('\0');
      CUmodule mod = nullptr;
      CUfunction fn = nullptr;
      check(d.module_load(&mod, ptx.data()), "cuModuleLoadData");
      try {
        check(d.module_function(&fn, mod, "scan_step"),
              "cuModuleGetFunction(scan_step)");
        CUdeviceptr src = a, dst = b, params = p;
        void *args[] = {&src, &dst, &params};
        check(d.launch(fn, g, 1, 1, static_cast<unsigned>(words / g), 1, 1, 0,
                       nullptr, args, nullptr),
              "cuLaunchKernel(scan_step)");
        check(d.ctx_synchronize(), "cuCtxSynchronize(scan_step)");
      } catch (...) {
        d.module_unload(mod);
        throw;
      }
      check(d.module_unload(mod), "cuModuleUnload");
      std::swap(a, b);
    }
    std::vector<char> actual(input.size());
    check(d.memcpy_dtoh(actual.data(), a, actual.size()),
          "cuMemcpyDtoH(result)");
    const auto output_path = dir + "/actual.bin";
    std::ofstream output(output_path, std::ios::binary);
    output.write(actual.data(), actual.size());
    output.close();
    if (!output)
      throw std::runtime_error("cannot write " + output_path);
    if (actual != expected) {
      size_t off = 0;
      while (off < actual.size() && actual[off] == expected[off])
        ++off;
      throw std::runtime_error(dir + " mismatch at byte " +
                               std::to_string(off));
    }
    std::cout << dir << ": " << words << " words, " << steps.size()
              << " scan_step dispatches matched expected.bin\n";
  } catch (...) {
    if (p)
      d.mem_free(p);
    if (b)
      d.mem_free(b);
    d.mem_free(a);
    throw;
  }
  if (p)
    check(d.mem_free(p), "cuMemFree(params)");
  check(d.mem_free(b), "cuMemFree(output)");
  check(d.mem_free(a), "cuMemFree(input)");
}

int main(int argc, char **argv) {
  try {
    if (argc < 2)
      throw std::runtime_error("usage: cuda-probe DIRECTORY...");
    for (int i = 1; i < argc; ++i)
      replay(nullptr, argv[i]);
    Driver d;
    check(d.init(0), "cuInit");
    CUdevice dev;
    check(d.device_get(&dev, 0), "cuDeviceGet");
    char gpu[256]{};
    check(d.device_name(gpu, sizeof(gpu), dev), "cuDeviceGetName");
    CUcontext ctx;
    check(d.ctx_create(&ctx, 0, dev), "cuCtxCreate");
    std::cout << "GPU: " << gpu << '\n';
    try {
      for (int i = 1; i < argc; ++i)
        replay(&d, argv[i]);
    } catch (...) {
      d.ctx_destroy(ctx);
      throw;
    }
    check(d.ctx_destroy(ctx), "cuCtxDestroy");
  } catch (const std::exception &e) {
    std::cerr << "error: " << e.what() << '\n';
    return 1;
  }
}
