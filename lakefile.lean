import Lake

open Lake DSL

package LamportClock where
  version := v!"0.1.0"
  leanOptions := #[⟨ `veil.smt.trust, .ofBool false ⟩]

require mathlib from git "https://github.com/verse-lab/veil" @ "v4.36.0"

@[default_target]
lean_lib LamportClock where
