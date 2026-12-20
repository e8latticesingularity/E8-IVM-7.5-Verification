import Lake
open Lake DSL

package «e8-ivm-lean» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

@[default_target]
lean_lib E8IVM where
  globs := #[.andSubmodules `E8IVM]

lean_exe e8_ivm_audit where
  root := `Main
