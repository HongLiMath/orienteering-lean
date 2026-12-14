import Lean
import Orienteering

open Lean
open Orienteering
set_option maxHeartbeats 0

/- A source-level regression test. Follow references in definition bodies
   from run. Theorem proofs and the specification in the result theorem
   are outside this traversal. This check supplements the work proof. -/
run_cmd do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[``Orienteering.Binary.Complete.run]
  for _ in [:1000000] do
    if stack.isEmpty then break
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "could not resolve {n}"
    if let .thmInfo _ := ci then continue
    if let some v := ci.value? (allowOpaque := true) then
      for name in v.getUsedConstants do
        unless seen.contains name do stack := stack.push name
  unless stack.isEmpty do throwError "dependency traversal did not finish"
  for n in #[``Orienteering.words, ``Orienteering.allWords, ``Orienteering.optimum,
      ``Orienteering.approximate, ``Orienteering.Binary.allBatches,
      ``Orienteering.Growth.Completion.Restricted.Series.Loops.Regions.Search.Calibration.algorithm,
      ``Classical.choice] do
    if seen.contains n then throwError "unexpected reference from the solver to {n}"
    IO.println s!"No reference to {n}"
  for n in #[``Orienteering.Binary.Complete.solve, ``Orienteering.Binary.subdivideData,
      ``Orienteering.Binary.Complete.generate, ``Orienteering.Binary.Complete.parts,
      ``Orienteering.Binary.Marked.run, ``Orienteering.Binary.Lanes.three,
      ``Orienteering.Binary.reduceBatches, ``Orienteering.Binary.select] do
    unless seen.contains n do throwError "missing reference from the solver to {n}"
    IO.println s!"Found {n}"
  IO.println s!"Traversed {seen.size} references"
