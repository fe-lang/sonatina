use sonatina_ir::{Module, isa::evm::Evm, module::FuncRef};
use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, TargetTriple, Vendor};

use crate::machinst::lower::SectionWorkModule;

use super::{EvmBackend, EvmPreparedSection};

pub fn evm_triple(version: EvmVersion) -> TargetTriple {
    TargetTriple::new(
        Architecture::Evm,
        Vendor::Ethereum,
        OperatingSystem::Evm(version),
    )
}

pub fn evm_backend(version: EvmVersion) -> EvmBackend {
    EvmBackend::new(Evm::new(evm_triple(version)))
}

/// The default target triple for EVM tests.
pub fn osaka_triple() -> TargetTriple {
    evm_triple(EvmVersion::Osaka)
}

/// An [`EvmBackend`] for [`osaka_triple`].
pub fn osaka_backend() -> EvmBackend {
    evm_backend(EvmVersion::Osaka)
}

pub fn prepare_root(
    module: &Module,
    backend: &EvmBackend,
    entry: FuncRef,
) -> Result<EvmPreparedSection, String> {
    backend.prepare_section(SectionWorkModule::from_roots(module, entry, &[], &[]))
}

/// An [`EvmBackend`] for the `evm-ethereum-bogota` target, which accepts the frame
/// transaction instructions.
pub fn bogota_backend() -> EvmBackend {
    evm_backend(EvmVersion::Bogota)
}
