import Lake
open Lake DSL

package "StableMatchingBound2614" where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"
  @ "0df444a360eaa60ab8c11dca51a86af692955474"

require StableMatching from git
  "https://github.com/constantpi/StableMatchingLean.git"
  @ "v0.3.0"

@[default_target]
lean_lib StableMatchingBound2614
