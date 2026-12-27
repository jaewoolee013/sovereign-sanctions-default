import QR01

/-!
# Q-R01, audit

Walks through every declaration of the modules `QR01*`, collects all axioms that any of
them uses, and stops with an error if one outside the three standard axioms appears or if one of
these modules declares an axiom itself.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut mods : Array Name := #[]
  let mut used : NameSet := {}
  let mut own : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless m.toString.startsWith "QR01" do continue
    mods := mods.push m
    for c in env.header.moduleData[i]!.constNames do
      decls := decls + 1
      let some ci := env.find? c | continue
      if let ConstantInfo.thmInfo _ := ci then
        unless c.isInternal do thms := thms + 1
      if let ConstantInfo.axiomInfo _ := ci then own := own.push c
      for a in ← liftCoreM (collectAxioms c) do used := used.insert a
  logInfo m!"modules: {mods.size}, declarations checked: {decls}, theorems and lemmas among them: {thms}"
  logInfo m!"axioms used anywhere: {used.toList}"
  logInfo m!"axioms declared in these modules: {own.toList}"
  for a in used.toList do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"
  unless own.isEmpty do throwError "the modules declare axioms"
