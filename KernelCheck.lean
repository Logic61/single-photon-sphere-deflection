import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay the project's compiled proof terms into a fresh kernel environment.
Only external dependencies are imported. No project declaration is trusted as an import. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules : Array Name := #[`Deflection, `Profile, `Background, `Annulus, `Samples,
    `Observer, `Rescale, `Relativity, `Scattering, `ScatteringPerturb, `ScatteringPeaks]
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
  let targets : Array (Name × Name) := #[
    (`Deflection.arbitrarily_many_deflection_peaks, `Deflection.ArbitrarilyManyPeaks),
    (`Deflection.Scattering.arbitrarily_many_scattering_peaks, `Deflection.Scattering.ArbitrarilyManyScatteringPeaks)]
  let checked ← base.replay declarations
  for (mainName, statement) in targets do
    if base.contains mainName then
      throw <| IO.userError s!"Target theorem already present before replay: {mainName}"
    let some (.thmInfo theoremInfo) := checked.find? mainName
      | throw <| IO.userError s!"Target theorem missing after replay: {mainName}"
    unless theoremInfo.type == .const statement [] do
      throw <| IO.userError s!"Unexpected type: {mainName}"
    IO.println s!"Checked {mainName} : {statement}"
  IO.println s!"Kernel replay passed for {modules.size} project modules and {declarations.size} declarations."
  IO.println s!"Excluded {runtimeOnly} compiler/runtime declarations from kernel replay."

