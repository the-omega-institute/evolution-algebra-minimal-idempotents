// Bind the inputs of the original certificates to the registered Lean checks.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn lean_inputs() -> (sources: [&'static str; 7])
    ensures sources@.len() == 7,
{
    [
        include_str!("../../lean/Certificate.lean"),
        include_str!("../../lean/CharacteristicTwo.lean"),
        include_str!("../../lean/Extension.lean"),
        include_str!("../../lean-toolchain"),
        include_str!("../../lakefile.toml"),
        include_str!("../../lake-manifest.json"),
        include_str!("prepare-math.sh"),
    ]
}
}
