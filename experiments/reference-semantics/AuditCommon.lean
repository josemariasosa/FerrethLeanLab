import Lean
import FerrethLeanLab.FirstTheorem
import FerrethLeanLab.NotExpansion
import FerrethLeanLab.Extracted.NotImage
import SailRv64Spike.XoriSpike
import SailRv64Spike.LimbNotTriplet

open Lean Elab Command

namespace ReferenceAudit

private def node (tag : String) (fields : List Json := []) : Json :=
  .arr (#[toJson tag] ++ fields.toArray)

private partial def levelJson (params : List Name) : Level → Json
  | .zero => node "zero"
  | .succ l => node "succ" [levelJson params l]
  | .max l r => node "max" [levelJson params l, levelJson params r]
  | .imax l r => node "imax" [levelJson params l, levelJson params r]
  | .param n => if params.contains n then node "param" [toJson (params.idxOf n)]
                else node "unbound-level" [toJson (toString n)]
  | .mvar _ => node "mvar"

private partial def exprJson (params : List Name) : Expr → Json
  | .bvar i => node "bvar" [toJson i]
  | .fvar i => node "fvar" [toJson (toString i.name)]
  | .mvar i => node "mvar" [toJson (toString i.name)]
  | .sort l => node "sort" [levelJson params l]
  | .const n ls => node "const" [toJson (toString n), toJson (ls.map (levelJson params))]
  | .app f a => node "app" [exprJson params f, exprJson params a]
  | .lam _ t b bi => node "lam" [toJson (reprStr bi), exprJson params t, exprJson params b]
  | .forallE _ t b bi => node "forall" [toJson (reprStr bi), exprJson params t, exprJson params b]
  | .letE _ t v b nd => node "let" [exprJson params t, exprJson params v, exprJson params b, toJson nd]
  | .lit (.natVal n) => node "nat" [toJson n]
  | .lit (.strVal s) => node "str" [toJson s]
  | .mdata _ e => exprJson params e
  | .proj n i e => node "proj" [toJson (toString n), toJson i, exprJson params e]

private def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n part =>
    match part.toNat? with
    | some i => .num n i
    | none => .str n part) .anonymous

def emit (includeEvm : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let input ← IO.FS.readFile "audit/declarations.json"
  let .ok json := Json.parse input | throwError "invalid audit declaration manifest"
  let .ok (theorems : List String) := json.getObjValAs? (List String) "theorems"
    | throwError "missing theorem manifest"
  let .ok (definitions : List String) := json.getObjValAs? (List String) "definitions"
    | throwError "missing definition manifest"
  let names := if includeEvm then theorems ++ ["Ethereum.EVM.step_not"] else theorems
  for s in names do
    let n := parseName s
    let some info := env.find? n | throwError "missing audited declaration {n}"
    match info with
    | .thmInfo _ =>
      let axioms ← Lean.collectAxioms n
      let row := Json.mkObj [
        ("name", toJson (toString n)),
        ("kind", toJson "theorem"),
        ("universes", toJson info.levelParams.length),
        ("type", exprJson info.levelParams info.type),
        ("axioms", toJson (axioms.map toString))]
      IO.println ("REFERENCE_AUDIT " ++ row.compress)
    | _ => throwError "expected theorem {n}"
  for s in definitions do
    let n := parseName s
    let some info := env.find? n | throwError "missing audited definition {n}"
    let value ← match info with
      | .defnInfo v => pure (exprJson v.levelParams v.value)
      | .inductInfo v =>
        pure (toJson (v.ctors.map toString))
      | _ => throwError "unexpected declaration kind {n}"
    let row := Json.mkObj [
      ("name", toJson (toString n)), ("kind", toJson "definition"),
      ("universes", toJson info.levelParams.length),
      ("type", exprJson info.levelParams info.type), ("value", value)]
    IO.println ("REFERENCE_AUDIT " ++ row.compress)

end ReferenceAudit

