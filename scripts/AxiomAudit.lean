/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess
import DependentEmpiricalProcessExamples
import EmpiricalProcess
import EmpiricalProcessExamples

/-!
# Axiom audit of both libraries

Run `lake env lean scripts/AxiomAudit.lean` after `lake build` and
`lake build EmpiricalProcessExamples DependentEmpiricalProcessExamples`.

The script visits every constant declared in a module of the libraries or of their examples
(theorems, definitions, instances, private and automatically generated declarations alike) and
follows every constant their types and values mention, through Mathlib and core Lean. It
succeeds only if

* none of these modules declares an axiom, and
* the axioms reached are among `propext`, `Classical.choice` and `Quot.sound`.

A proof that uses `sorry` reaches `sorryAx`, and `native_decide` reaches `Lean.ofReduceBool`, so
both are rejected. Set the environment variable `AUDIT_NAMES` to a file path to write the
visited library constants there, one per line.
-/

open Lean Elab Command

namespace EmpiricalProcess.AxiomAudit

/-- The axioms a declaration of the library may depend on. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The constants mentioned in the type and value of a constant. -/
def usedConstants (info : ConstantInfo) : Array Name :=
  let fromValue := match info with
    | .defnInfo v => v.value.getUsedConstants
    | .thmInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  info.type.getUsedConstants ++ fromValue

/-- All axioms reachable from `roots`, with the set of visited constants. -/
partial def reach (env : Environment) (roots : Array Name) : NameSet × NameSet := Id.run do
  let kernel := env.checked.get
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut stack := roots
  while h : 0 < stack.size do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    if let some info := kernel.find? c then
      if info matches .axiomInfo _ then axioms := axioms.insert c
      for d in usedConstants info do
        unless visited.contains d do stack := stack.push d
  return (axioms, visited)

/-- The audit. `isLibraryModule` selects the modules whose constants are the roots. -/
def run (isLibraryModule : Name → Bool) : CommandElabM Unit := do
  let env ← getEnv
  let kernel := env.checked.get
  let modules := env.header.moduleNames
  let mut roots : Array Name := #[]
  let mut declared : Array Name := #[]
  for (c, info) in kernel.constants.map₁ do
    let some idx := env.getModuleIdxFor? c | continue
    if isLibraryModule modules[idx.toNat]! then
      roots := roots.push c
      if info matches .axiomInfo _ then declared := declared.push c
  let (axioms, _) := reach env roots
  let extra := axioms.toList.filter (!allowed.contains ·)
  if let some path ← IO.getEnv "AUDIT_NAMES" then
    IO.FS.writeFile path (String.intercalate "\n" (roots.qsort Name.lt |>.toList.map toString))
  unless declared.isEmpty do
    throwError "axioms declared in the library: {declared.qsort Name.lt}"
  unless extra.isEmpty do
    let users := roots.filter fun c =>
      match kernel.find? c with
      | some info => (usedConstants info).any (extra.contains ·)
      | none => false
    throwError "axioms outside the allowed set: {extra}\nused directly by: {users.qsort Name.lt}"
  if roots.isEmpty then throwError "no library constants found"
  logInfo m!"audited {roots.size} declarations; axioms: {axioms.toList.map toString |>.mergeSort}"

end EmpiricalProcess.AxiomAudit

/-- The libraries that are audited. -/
def EmpiricalProcess.AxiomAudit.libraries : List Name :=
  [`EmpiricalProcess, `EmpiricalProcessExamples, `DependentEmpiricalProcess, `DependentEmpiricalProcessExamples]

run_cmd EmpiricalProcess.AxiomAudit.run fun m => EmpiricalProcess.AxiomAudit.libraries.any fun l => l.isPrefixOf m
