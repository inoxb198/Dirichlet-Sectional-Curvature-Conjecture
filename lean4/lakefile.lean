import Lake
open Lake DSL

package curvatureFormalization where
  version := v!"0.2.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.19.0"

@[default_target]
lean_lib BetaCurvature

@[default_target]
lean_lib CurvatureFormalization

/-- Generated Lean proof terms for exact coverage of selected archived leaf covers. -/
lean_lib ArchiveCertificateData

/-- End-to-end continuation: full compound contraction, embedding derivatives,
vector-level Gauss--Weingarten derivation, and certificate-level scalar assembly. -/
@[default_target]
lean_lib CurvatureFormalizationEndToEnd
