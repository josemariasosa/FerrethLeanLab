import Lean
import Bridge

open Lean Elab Command

namespace BridgeAudit

/-! Pure FIPS 180-4 SHA-256 over `ByteArray` to bind audit records to actual resolved files. -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def hexByte (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits[(b >>> 4).toNat]!
  let lo := digits[(b &&& 0xf).toNat]!
  String.ofList [hi, lo]

private def hexU32 (w : UInt32) : String :=
  hexByte ((w >>> 24).toUInt8) ++ hexByte ((w >>> 16).toUInt8) ++
  hexByte ((w >>> 8).toUInt8) ++ hexByte (w.toUInt8)

private def sha256Hex (input : ByteArray) : String := Id.run do
  let bitLen : UInt64 := input.size.toUInt64 * 8
  let mut data := input.push 0x80
  while data.size % 64 != 56 do
    data := data.push 0x00
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    data := data.push ((bitLen >>> shift).toUInt8)
  let mut h : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  let blocks := data.size / 64
  for blk in [0:blocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      let o := base + i * 4
      let word : UInt32 :=
        (data[o]!.toUInt32 <<< 24) ||| (data[o + 1]!.toUInt32 <<< 16) |||
        (data[o + 2]!.toUInt32 <<< 8) ||| data[o + 3]!.toUInt32
      w := w.set! i word
    for i in [16:64] do
      let s0 := rotr32 w[i - 15]! 7 ^^^ rotr32 w[i - 15]! 18 ^^^ (w[i - 15]! >>> 3)
      let s1 := rotr32 w[i - 2]! 17 ^^^ rotr32 w[i - 2]! 19 ^^^ (w[i - 2]! >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    let mut f := h[5]!
    let mut g := h[6]!
    let mut hh := h[7]!
    for i in [0:64] do
      let S1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + S1 + ch + sha256K[i]! + w[i]!
      let S0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := S0 + maj
      hh := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
           h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
  return String.join (h.toList.map hexU32)

/-! Canonical `Level` and `Expr` serialization matching Step 1 (`AuditCommon.lean`). -/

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

private def kindOfInfo : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

private def dedupSorted (xs : List String) : List String :=
  let sorted := xs.toArray.qsort (· < ·) |>.toList
  sorted.foldr (fun x acc => match acc with | y :: _ => if x == y then acc else x :: acc | [] => [x]) []

private def underDir (path dir : String) : Bool :=
  path.startsWith (dir ++ "/")

private def emitConstant (modName n : Name) (info : ConstantInfo) : CommandElabM Unit := do
  let axioms ← Lean.collectAxioms n
  let kind := kindOfInfo info
  let baseFields : List (String × Json) := [
    ("module", toJson (toString modName)),
    ("name", toJson (toString n)),
    ("kind", toJson kind),
    ("universes", toJson info.levelParams.length),
    ("type", exprJson info.levelParams info.type),
    ("axioms", toJson (axioms.map toString))
  ]
  let fields := match info with
    | .defnInfo v => baseFields ++ [("value", exprJson v.levelParams v.value)]
    | .opaqueInfo v => baseFields ++ [("value", exprJson v.levelParams v.value)]
    | .inductInfo v => baseFields ++ [("ctors", toJson (v.ctors.map toString))]
    | _ => baseFields
  IO.println ("BRIDGE_AUDIT " ++ (Json.mkObj fields).compress)

def emit : CommandElabM Unit := do
  let env ← getEnv
  let nonce := (← IO.getEnv "BRIDGE_AUDIT_NONCE").getD ""
  let srcPath ← Lean.getSrcSearchPath

  let localBuildDir := (← IO.FS.realPath ".lake/build/lib/lean").toString
  let packagesDir := (← IO.FS.realPath ".lake/packages").toString
  let toolchainDir := (← IO.FS.realPath ".toolchains").toString

  -- Classify EVERY transitively imported module by its actual resolved `.olean` path.
  -- Reject any module resolved outside {local build, pinned .lake/packages, pinned .toolchains}.
  let mut localMods : Array Name := #[]
  for modName in env.header.moduleNames do
    let oleanReal := (← IO.FS.realPath (← Lean.findOLean modName)).toString
    if underDir oleanReal localBuildDir then
      localMods := localMods.push modName
    else if underDir oleanReal packagesDir || underDir oleanReal toolchainDir then
      pure ()
    else
      throwError "module {modName} resolved outside permitted roots: {oleanReal}"

  let sortedLocalMods := localMods.qsort (fun a b => toString a < toString b)

  let mut modSummaries : List (String × Json) := []
  let mut directImports : List (String × Json) := []
  let mut resolvedInputs : List (String × Json) := []
  let mut totalConsts : Nat := 0
  let mut totalExtras : Nat := 0

  -- Inspect EVERY local module in the transitive import closure, resolving actual `.lean` and `.olean` paths.
  for modName in sortedLocalMods do
    let some idx := env.getModuleIdx? modName | throwError "missing audited module {modName}"
    let data := env.header.moduleData[idx.toNat]!
    totalConsts := totalConsts + data.constNames.size
    totalExtras := totalExtras + data.extraConstNames.size
    modSummaries := modSummaries ++ [(toString modName, Json.mkObj [
      ("const_count", toJson data.constNames.size),
      ("extra_count", toJson data.extraConstNames.size)
    ])]
    let imps := dedupSorted (data.imports.toList.map (fun i => toString i.module))
    directImports := directImports ++ [(toString modName, toJson imps)]

    let oleanReal ← IO.FS.realPath (← Lean.findOLean modName)
    let leanReal ← IO.FS.realPath (← Lean.findLean srcPath modName)
    let oleanSha := sha256Hex (← IO.FS.readBinFile oleanReal)
    let leanSha := sha256Hex (← IO.FS.readBinFile leanReal)
    resolvedInputs := resolvedInputs ++ [(toString modName, Json.mkObj [
      ("lean_realpath", toJson leanReal.toString),
      ("lean_sha256", toJson leanSha),
      ("olean_realpath", toJson oleanReal.toString),
      ("olean_sha256", toJson oleanSha)
    ])]

  let metaRow := Json.mkObj [
    ("lean_version", toJson Lean.versionString),
    ("lean_githash", toJson Lean.githash),
    ("nonce", toJson nonce),
    ("local_modules", toJson (sortedLocalMods.toList.map toString)),
    ("direct_imports", Json.mkObj directImports),
    ("resolved_inputs", Json.mkObj resolvedInputs),
    ("modules", Json.mkObj modSummaries)
  ]
  IO.println ("BRIDGE_AUDIT_META " ++ metaRow.compress)

  -- Independently enumerate EVERY elaborated declaration and compiler extra across ALL local modules.
  for modName in sortedLocalMods do
    let some idx := env.getModuleIdx? modName | throwError "missing audited module {modName}"
    let data := env.header.moduleData[idx.toNat]!
    let sortedConsts := data.constNames.qsort (fun a b => toString a < toString b)
    for n in sortedConsts do
      let some info := env.find? n | throwError "elaborated constant absent from env: {n}"
      emitConstant modName n info
    let sortedExtras := data.extraConstNames.qsort (fun a b => toString a < toString b)
    for n in sortedExtras do
      match env.find? n with
      | some info => emitConstant modName n info
      | none =>
        let axioms ← Lean.collectAxioms n
        let row := Json.mkObj [
          ("module", toJson (toString modName)),
          ("name", toJson (toString n)),
          ("in_env", toJson false),
          ("axioms", toJson (axioms.map toString))
        ]
        IO.println ("BRIDGE_AUDIT_EXTRA " ++ row.compress)

  let endRow := Json.mkObj [
    ("total_consts", toJson totalConsts),
    ("total_extras", toJson totalExtras)
  ]
  IO.println ("BRIDGE_AUDIT_END " ++ endRow.compress)

end BridgeAudit

run_cmd BridgeAudit.emit
