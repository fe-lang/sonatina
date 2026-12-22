mod bit_field;
pub(crate) mod branch;
pub(crate) mod copy;
pub(crate) mod final_spills;
pub(crate) mod free_ptr_floor;
pub(crate) mod heap_state;
pub(crate) mod lazy_frame;
pub(crate) mod lower;
pub(crate) mod module;
pub(crate) mod pipeline;
pub(crate) mod placement;
pub(crate) mod prepare;
mod schedule;
mod switch;
pub(crate) mod verify;

#[cfg(test)]
mod tests;
