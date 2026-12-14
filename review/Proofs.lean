import Lean
import Orienteering

open Lean
set_option maxHeartbeats 0

/- Gather every logical declaration of every imported project module.
   Check the complete dependency closure, including types and proofs. -/
run_cmd do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut other : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Orienteering).isPrefixOf m do continue
    for ci in d.constants do
      if ci.isUnsafe || ci.isPartial then
        other := other.insert ci.name
        unless ci.isPartial && !ci.isUnsafe && ci.name.toString.endsWith "._unsafe_rec" do
          throwError "unexpected declaration excluded from replay {ci.name}"
        continue
      stack := stack.push ci.name
  let roots := stack.size
  let mut axioms : Std.HashSet Name := {}
  for _ in [:5000000] do
    if stack.isEmpty then break
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "cannot resolve {n}"
    if let .axiomInfo _ := ci then axioms := axioms.insert n
    if other.contains n then throwError "unexpected dependency {n}"
    for v in ci.getUsedConstantsAsSet do
      unless seen.contains v do stack := stack.push v
  unless stack.isEmpty do throwError "incomplete traversal"
  for n in axioms do
    unless #[``Quot.sound, ``Classical.choice, ``propext].contains n do
      throwError "unexpected logical dependency {n}"
    IO.println s!"Depends on {n}"
  IO.println s!"Project entries {roots}, distinct references {seen.size}, compiler helpers unused {other.size}"
