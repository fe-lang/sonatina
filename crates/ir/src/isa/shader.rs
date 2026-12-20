//! Shader target with a byte-addressed private arena. The typed interface
//! layout and bindings belong to the shader compilation contract.

use sonatina_triple::{Architecture, TargetTriple};

use super::{Isa, TypeLayout, native};
use crate::{
    AddressSpaceDesc, AddressSpaceId, AddressSpaceInfo, AddressSpaceKind,
    inst::native::inst_set::NativeInstSet,
};

pub mod space {
    use crate::AddressSpaceId;

    pub const MEMORY: AddressSpaceId = AddressSpaceId::new(0);
}

struct ShaderAddressSpaces;

static SPACES: [AddressSpaceDesc; 1] = [AddressSpaceDesc {
    id: space::MEMORY,
    name: "private_arena",
    kind: AddressSpaceKind::Linear,
    immutable: false,
}];

impl AddressSpaceInfo for ShaderAddressSpaces {
    fn default_space(&self) -> AddressSpaceId {
        space::MEMORY
    }

    fn desc(&self, id: AddressSpaceId) -> AddressSpaceDesc {
        SPACES[id.as_u32() as usize]
    }

    fn all_spaces(&self) -> &'static [AddressSpaceDesc] {
        &SPACES
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Shader {
    triple: TargetTriple,
}

impl Shader {
    pub fn new(triple: TargetTriple) -> Self {
        assert_eq!(triple.architecture, Architecture::Shader);
        Self { triple }
    }
}

impl Isa for Shader {
    type InstSet = NativeInstSet;

    fn triple(&self) -> TargetTriple {
        self.triple
    }

    fn inst_set(&self) -> &'static Self::InstSet {
        native::inst_set()
    }

    fn type_layout(&self) -> &'static dyn TypeLayout {
        &native::WASM32_TYPE_LAYOUT
    }

    fn address_spaces(&self) -> &'static dyn AddressSpaceInfo {
        &ShaderAddressSpaces
    }
}
