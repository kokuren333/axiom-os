import Lake
open Lake DSL

package «axiom-os» where
  version := v!"0.1.0"

@[default_target]
lean_lib AxiomLang where
  srcDir := "src"

lean_lib AxiomProofs where
  srcDir := "proofs"

lean_lib AxiomVM where
  srcDir := "src"
