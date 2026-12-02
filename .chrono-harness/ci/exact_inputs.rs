// Bind the original exact-search program and its published output to the check.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn exact_inputs() -> (sources: [&'static str; 6])
    ensures sources@.len() == 6,
{
    [
        include_str!("../../scripts/exact_search.py"),
        include_str!("../../scripts/exact_results.json"),
        include_str!("../../.config/mise/conf.d/math.toml"),
        include_str!("check-exact.py"),
        include_str!("exact-requirements.txt"),
        include_str!("prepare-math.sh"),
    ]
}
}
