import PS
import Submission
import Lean.Util.CollectAxioms

/-! Traverse the union of the axiom dependencies of every kernel constant
from the project modules, including internal and generated declarations. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut code : Array Name := #[]
  let mut mods := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if Name.isPrefixOf `PS mod || mod == `Submission then
      mods := mods + 1
      for n in data.constNames do
        let some ci := env.find? n | throwError "unknown constant {n}"
        if ci.isUnsafe then
          if ci.isTheorem then throwError "unsafe theorem {n}"
          code := code.push n
        else
          roots := roots.push n
      IO.println s!"module {mod} {data.constNames.size}"
  unless roots.size > 0 do throwError "empty declaration set"
  let visit := roots.forM Lean.CollectAxioms.collect
  let (_, state) := (visit.run env).run {}
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for a in state.axioms do
    unless allowed.contains a do throwError "unexpected axiom {a}"
  IO.println s!"Checked {mods} modules and {roots.size} safe kernel constants"
  IO.println s!"Safe axiom union {state.axioms}"
  let (_, raw) := ((code.forM Lean.CollectAxioms.collect).run env).run {}
  IO.println s!"Unsafe compiler declarations (separate from proofs) {code.size}"
  IO.println s!"Unsafe compiler axiom union {raw.axioms}"
