/-
Copyright (c) 2026 QC2 LLC. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Hossein Azari Soufiani
-/
module

public import Lean

/-!
# A direct comparison of the Challenge and the Solution

Loads the environment of `Challenge` and that of `Solution` and checks, for every constant the
Challenge declares: the Solution's environment has it; a definition, inductive type, constructor or
recursor is identical (type and value); a theorem has the identical statement. For every theorem
named in `comparator.json` it prints the axioms its proof in the Solution uses; only those listed
are allowed (`permitted_axioms`). It then checks the same for every declaration of the library and of
the Solution. Exit code 0 when all checks pass.

Run from the package root: `lake env lean --run scripts/Compare.lean`
-/

open Lean

/-- The axioms that the constant `n` depends on, collected in the second component. -/
partial def axiomsOf (env : Environment) (n : Name) : StateM (NameSet × NameSet) Unit := do
  let (seen, ax) ← get
  if seen.contains n then return
  set (seen.insert n, ax)
  match env.find? n with
  | some (.axiomInfo _) => modify fun (s, a) => (s, a.insert n)
  | some ci => for d in ci.getUsedConstantsAsSet.toList do axiomsOf env d
  | none => pure ()

/-- An auxiliary proof Lean abstracted out of a definition (`foo._proof_3`): which one a term points
to depends on the file it was compiled in, and proofs are irrelevant, so it is compared as a hole.
-/
def isAuxProof (env : Environment) (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof_" && (env.find? n matches some (.thmInfo _))
  | _ => false

/-- A term with auxiliary proofs replaced by a hole and universe parameters renamed by position
(hygienic universe names of derived constants differ between files). -/
def normalize (env : Environment) (lps : List Name) (e : Expr) : Expr :=
  let pos := (List.range lps.length).map fun i => Level.param (Name.mkSimple s!"u_{i}")
  (e.instantiateLevelParams lps pos).replace fun s => match s with
    | .const c _ => if isAuxProof env c then some (mkConst `_aux_proof) else none
    | _ => none

/-- Compare the Challenge with the Solution; exit code `0` when every check passes. -/
public def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let names : Array Name :=
    (← IO.ofExcept (cfg.getObjValAs? (Array String) "theorem_names")).map String.toName
  let allowed : List Name :=
    (← IO.ofExcept (cfg.getObjValAs? (Array String) "permitted_axioms")).toList.map String.toName
  let ch ← importModules #[{ module := `Challenge }] {}
  let so ← importModules #[{ module := `Solution }] {}
  let some idx := ch.getModuleIdx? `Challenge | throw <| IO.userError "no module Challenge"
  let mut bad := 0
  let mut nDef := 0
  let mut thms : Array Name := #[]
  for (n, ci) in ch.constants.map₁.toList do
    if ch.getModuleIdxFor? n != some idx || isAuxProof ch n then continue
    let some cs := so.find? n
      | IO.println s!"MISSING in Solution: {n}"; bad := bad + 1; continue
    if ci.levelParams.length != cs.levelParams.length ||
        normalize ch ci.levelParams ci.type != normalize so cs.levelParams cs.type then
      IO.println s!"TYPE DIFFERS: {n}"; bad := bad + 1; continue
    match ci, cs with
    | .thmInfo _, .thmInfo _ => thms := thms.push n
    | .thmInfo _, _ => IO.println s!"KIND DIFFERS: {n}"; bad := bad + 1
    | .defnInfo d, .defnInfo e =>
      nDef := nDef + 1
      if normalize ch d.levelParams d.value != normalize so e.levelParams e.value then
        IO.println s!"VALUE DIFFERS: {n}"; bad := bad + 1
    | .inductInfo d, .inductInfo e =>
      nDef := nDef + 1
      if d.ctors != e.ctors || d.numParams != e.numParams || d.numIndices != e.numIndices then
        IO.println s!"INDUCTIVE DIFFERS: {n}"; bad := bad + 1
    | .ctorInfo _, .ctorInfo _ => nDef := nDef + 1
    | .recInfo _, .recInfo _ => nDef := nDef + 1
    | .opaqueInfo _, .opaqueInfo _ => nDef := nDef + 1
    | _, _ => IO.println s!"KIND DIFFERS: {n}"; bad := bad + 1
  IO.println s!"definitions identical: {nDef}; statements identical: {thms.size}"
  for n in names do
    if !thms.contains n then
      IO.println s!"NOT A MATCHED THEOREM OF THE CHALLENGE: {n}"; bad := bad + 1; continue
    let (_, (_, ax)) := (axiomsOf so n).run ({}, {})
    let axs := ax.toList.map toString
    let extra := ax.toList.filter fun a => !allowed.contains a
    if !extra.isEmpty then bad := bad + 1
    IO.println s!"{n}: axioms {axs}{if extra.isEmpty then "" else " NOT ALLOWED"}"
  -- Every declaration of the library and of the Solution, not only the ten theorems.
  let ours : Name → Bool := fun m => m == `Solution || (`QubitsOrAIPredictor).isPrefixOf m
  let mods := so.allImportedModuleNames
  let mut st : NameSet × NameSet := ({}, {})
  let mut nAll := 0
  for (n, _) in so.constants.map₁.toList do
    let some i := so.getModuleIdxFor? n | continue
    let some m := mods[i.toNat]? | continue
    if !ours m then continue
    nAll := nAll + 1
    st := ((axiomsOf so n).run st).2
  let extraAll := st.2.toList.filter fun a => !allowed.contains a
  if !extraAll.isEmpty then bad := bad + 1
  let mark := if extraAll.isEmpty then "" else " NOT ALLOWED"
  IO.println s!"all {nAll} declarations of the library and the Solution: axioms \
    {st.2.toList.map toString}{mark}"
  IO.println (if bad == 0 then "COMPARE: PASS" else s!"COMPARE: FAIL ({bad})")
  return if bad == 0 then 0 else 1
