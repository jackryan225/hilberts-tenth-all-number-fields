import AllFieldsH10
import Lean

/-!
# Axiom sweep for every declaration in the `AllFieldsH10.*` modules

For every constant whose defining module is `AllFieldsH10` or `AllFieldsH10.*`, run
`Lean.collectAxioms` and require the result to be a subset of
`{propext, Classical.choice, Quot.sound}`. Any other axiom (in particular `sorryAx`,
`Lean.ofReduceBool` from `native_decide`, or a custom `axiom`) is a violation, and the file
then fails with an error (non-zero exit code of `lake env lean`).
-/

open Lean Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isAllFieldsModule (m : Name) : Bool :=
  m == `AllFieldsH10 || (`AllFieldsH10).isPrefixOf m

run_cmd do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let mut targets : Array Name := #[]
  let mut userDecls : Nat := 0
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if isAllFieldsModule modNames[idx.toNat]! then
        targets := targets.push n
        unless n.isInternalDetail do userDecls := userDecls + 1
  let mods := modNames.filter isAllFieldsModule
  let mut violations : Array (Name × Array Name) := #[]
  let mut used : NameSet := {}
  for n in targets do
    let axs ← liftCoreM <| Lean.collectAxioms n
    for a in axs do used := used.insert a
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    unless bad.isEmpty do violations := violations.push (n, bad)
  logInfo m!"modules swept ({mods.size}): {mods.toList}"
  logInfo m!"total constants checked: {targets.size}"
  logInfo m!"user declarations checked (non-internal names): {userDecls}"
  logInfo m!"axioms used (union): {used.toList}"
  logInfo m!"violations: {violations.size}"
  unless violations.isEmpty do
    throwError m!"axiom violations: {violations.toList}"
  if mods.size != 8 then
    throwError m!"expected 8 AllFieldsH10 modules (root + 7), found {mods.size}"

#print axioms OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc
#print axioms AllFieldsH10.OAI_VerbatimSpecs.sharpHigherAbcSpec_holds
#print axioms AllFieldsH10.OAI_VerbatimSpecs.coverageSpec_holds
#print axioms AllFieldsH10.OAI_VerbatimSpecs.solveCorrectSpec_holds
#print axioms AllFieldsH10.OAI_VerbatimSpecs.prescribedCorrectSpec_holds
#print axioms AllFieldsH10.FinalAllFields.sharp_higher_abc_verbatim
#print axioms AllFieldsH10.FinalAllFields.abc_single_exponent
#print axioms AllFieldsH10.FinalAllFields.sec3_odd_contact_height
#print axioms AllFieldsH10.FinalAllFields.sec3_odd_contact_height_weilHeight
#print axioms AllFieldsH10.FinalAllFields.carrierOfSetup
#print axioms AllFieldsH10.FinalAllFields.exists_admissible_setup
#print axioms AllFieldsH10.FinalAllFields.uniform_subring_polynomial_master
#print axioms AllFieldsH10.FinalAllFields.natIntegers_isDiophantine_of_fieldSetup
#print axioms AllFieldsH10.FinalAllFields.uniform_subring_polynomial_of_fieldSetup
#print axioms AllFieldsH10.FinalAllFields.semilocal_ring_seven_var_mvPoly
#print axioms AllFieldsH10.FinalAllFields.semilocal_ring_seven_var_soundness
#print axioms AllFieldsH10.FinalAllFields.eisenstein_Z_diophantine_mvPoly
