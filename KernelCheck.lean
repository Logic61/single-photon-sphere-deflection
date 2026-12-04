import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay the project's compiled proof terms into a fresh kernel environment.
Only external dependencies are imported. No project declaration is trusted as an import. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules : Array Name := #[`Deflection, `Profile, `Background, `Annulus, `Samples,
    `Observer, `Rescale, `Relativity]
  let mut external : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut runtimeOnly := 0
  for mod in modules do
    let (data, _) ← readModuleData (← findOLean mod)
    for dep in data.imports do
      if !modules.contains dep.module && !external.any (fun i => i.module == dep.module) then
        external := external.push dep
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        -- Lean generates executable specializations even for standard-library products.
        -- Environment.replay handles kernel declarations; these compiler products are separate.
        runtimeOnly := runtimeOnly + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected project axiom: {ci.name}"
      declarations := declarations.insert ci.name ci
  let base ← importModules external {} 0
  let mainName := `Deflection.arbitrarily_many_deflection_peaks
  if base.contains mainName then
    throw <| IO.userError "Target theorem was already present before replay"
  let checked ← base.replay declarations
  let some (.thmInfo theoremInfo) := checked.find? mainName
    | throw <| IO.userError "Target theorem missing after replay"
  unless theoremInfo.type == .const `Deflection.ArbitrarilyManyPeaks [] do
    throw <| IO.userError "Unexpected type of target theorem"
  IO.println s!"Kernel replay passed for {modules.size} project modules and {declarations.size} declarations."
  IO.println s!"Excluded {runtimeOnly} compiler/runtime declarations from kernel replay."
  IO.println s!"Checked {mainName} : Deflection.ArbitrarilyManyPeaks"

