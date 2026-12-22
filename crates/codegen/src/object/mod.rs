pub mod artifact;
pub mod compile;
pub mod data;
pub mod error;
mod geas;
pub mod link;
pub mod lowering;
pub mod resolve;

use crate::isa::evm::PushWidthPolicy;
pub use artifact::{
    FunctionStackPlan, MachineInstId, OBSERVABILITY_SCHEMA_VERSION, ObjectArtifact,
    ObjectObservability, PcAttribution, PcMapEntry, PcMapUnit, SectionArtifact,
    SectionObservability, StackBefore, SymbolDef, SymbolId, UnmappedReason, UnmappedReasonCoverage,
};
pub use compile::{compile_all_objects, compile_object};
pub use data::encode_gv_initializer_to_bytes;
pub use error::ObjectCompileError;
pub use geas::GeasSource;
pub use resolve::{
    ObjectId, ResolvedEmbed, ResolvedObject, ResolvedProgram, ResolvedSection, SectionId,
};
use sonatina_verifier::{VerificationLevel, VerifierConfig};

#[derive(Debug, Clone)]
pub struct CompileOptions {
    pub fixup_policy: PushWidthPolicy,
    pub emit_symtab: bool,
    pub emit_observability: bool,
    /// Keep each section's `SectionLowering`. The backend must record what it
    /// is built from (`EvmBackend::with_lowering_record`).
    pub emit_lowering: bool,
    /// Keep a reassemblable geas listing of each linked EVM section.
    pub emit_geas: bool,
    pub verifier_cfg: VerifierConfig,
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            fixup_policy: PushWidthPolicy::default(),
            emit_symtab: false,
            emit_observability: false,
            emit_lowering: false,
            emit_geas: false,
            verifier_cfg: VerifierConfig::for_level(VerificationLevel::Fast),
        }
    }
}
