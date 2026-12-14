import Lean

open Lean

/-- Replay one project module at a time, keeping the checked kernel
environment between modules. This keeps private names module-local. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let full ← importModules #[{module := `Orienteering}] {} 0
  let goals := #[`Orienteering.binary_two_approximation, `Orienteering.binary_every_walk,
    `Orienteering.binary_records, `Orienteering.binary_coverage, `Orienteering.binary_time,
    `Orienteering.binary_route, `Orienteering.optimum_spec]
  for n in goals do
    unless (base.find? n).isNone do throw <| IO.userError s!"Invalid base {n}"
  let mut checked := base
  let mut mods := 0
  let mut count := 0
  let mut skipped := 0
  for m in full.header.moduleNames, d in full.header.moduleData do
    if !(`Orienteering).isPrefixOf m then
      unless (base.getModuleIdx? m).isSome do throw <| IO.userError s!"Missing library module {m}"
      continue
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in d.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Unexpected postulate {ci.name}"
      if (checked.toKernelEnv.find? ci.name).isSome then continue
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      decls := decls.insert ci.name ci
    try
      let next ← Environment.replay decls (checked.setMainModule m)
      checked := Environment.ofKernelEnv next.toKernelEnv
    catch e =>
      throw <| IO.userError s!"While replaying {m}\n{e}"
    for (n,_) in decls do
      unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
    count := count + decls.size
    mods := mods + 1
    if mods % 250 == 0 then IO.println s!"Replayed {mods} modules"
  IO.println s!"Modules {mods}, replayed declarations {count}, excluded by replay mode {skipped}"
  for n in goals do
    unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
    IO.println s!"Checked {n}"
