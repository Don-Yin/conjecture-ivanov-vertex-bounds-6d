import IvanovSixBridge

/-! Every declaration of the consumer, not a chosen list: what does each one rest on?
Run it with `lake env lean checks/all-axioms.lean` from the consumer. It fails if any
declaration of a module `IvanovSixBridge.*` depends on anything beyond the three standard
principles of Lean and Mathlib. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut perModule : Std.HashMap Name Nat := {}
  let mut total : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut used : Array Name := #[]
  for (name, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`IvanovSixBridge).isPrefixOf mod do continue
    total := total + 1
    perModule := perModule.insert mod (perModule.getD mod 0 + 1)
    let axs ← collectAxioms name
    for a in axs do
      unless used.contains a do used := used.push a
    unless axs.all (standard.contains ·) do bad := bad.push (name, axs)
  for (mod, n) in perModule.toList.mergeSort (fun a b => a.1.toString ≤ b.1.toString) do
    logInfo m!"{mod}: {toString n} declarations"
  let names := used.toList.mergeSort (fun a b => a.toString ≤ b.toString)
  logInfo m!"total: {toString total} declarations; principles used: {names}"
  unless bad.isEmpty do
    throwError "declarations resting on something else: {bad}"
  if total == 0 then throwError "no declaration found"
