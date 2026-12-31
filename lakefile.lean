import Lake
open Lake DSL

package Teorema3957EquivalenciaPuente where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema3957EquivalenciaPuente

lean_lib Teorema3957EquivalenciaPuenteVerificado
