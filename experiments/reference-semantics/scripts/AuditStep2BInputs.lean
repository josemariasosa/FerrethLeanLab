/- Appended to the accepted AuditBridge emitter with SourceSemantics.Not imported.
   This shares its canonical serializer and adds provenance for the upstream boundary. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let srcPath ← Lean.getSrcSearchPath
  for modName in [`Ethereum.Theory.OpcodeLemmas, `Ethereum.Semantics,
      `Ethereum.Instr, `Ethereum.UInt256, `Ethereum.State, `Ethereum.MachineState,
      `Ethereum.Sat256, `Ethereum.Fork, `Ethereum.GasConstants,
      `Ethereum.Data.Stack, `Ethereum.State.ExecutionEnv] do
    let some idx := env.getModuleIdx? modName | throwError "missing upstream module {modName}"
    let data := env.header.moduleData[idx.toNat]!
    let leanPath ← IO.FS.realPath (← Lean.findLean srcPath modName)
    let oleanPath ← IO.FS.realPath (← Lean.findOLean modName)
    IO.println ("STEP2B_UPSTREAM_INPUT " ++ (Json.mkObj [
      ("module", toJson (toString modName)),
      ("lean_realpath", toJson leanPath.toString),
      ("olean_realpath", toJson oleanPath.toString),
      ("direct_imports", toJson (data.imports.toList.map (fun i => toString i.module)))
    ]).compress)
  for n in [`Ethereum.EVM.step_not, `Ethereum.EVM.Xstep, `Ethereum.EVM.decode,
      `Ethereum.EVM.parseInstr, `Ethereum.EVM.D_J,
      `GasConstants.Gverylow, `Ethereum.UInt256.lnot, `Ethereum.Sat256.subNat] do
    let some info := env.find? n | throwError "missing upstream declaration {n}"
    let axioms ← Lean.collectAxioms n
    IO.println ("STEP2B_UPSTREAM_AXIOMS " ++ (Json.mkObj [
      ("name", toJson (toString n)),
      ("kind", toJson (BridgeAudit.kindOfInfo info)),
      ("universes", toJson info.levelParams.length),
      ("type", BridgeAudit.exprJson info.levelParams info.type),
      ("axioms", toJson (axioms.map toString))
    ]).compress)
