import PaperII.Final
import Lean.Util.CollectAxioms

/-! Inspect every declaration in the project modules in the final import,
including definitions that do not contribute to a named endpoint. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`Continuum, `Flypitch4, `Moore, `Neutral, `PaperII,
        `CardinalProof, `ClubProof, `CollapseProofInduction, `CollapseProof].any (·.isPrefixOf mod) then
      modules := modules + 1
      logInfo m!"SOURCE {mod}"
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{name} in {mod} depends on {ax}"
  if count == 0 then throwError "Empty audit"
  logInfo m!"Audited {count} declarations in {modules} modules."

open PaperII
#print MainTheorems
#print InaccessibleCases
#print Witness
#print PositionModel
#print CardinalModel
#print JointModel
#print PaperII.Ground
#print Labels
#print Neutral.Target.Admissible
#print PaperII.Retains
#print PaperII.Position.Enumeration
#check PaperII.actualH
#check PaperII.atH
#check PaperII.model
#check PaperII.fixed
#check PaperII.smallP
#check PaperII.smallQ
#check PaperII.HighPath.joint_model
#check PaperII.HighRandom.above
#check PaperII.HighSecond.above
#check PaperII.Product.at_index
#check PaperII.main
#check PaperII.qOnly
#check PaperII.upperPositions
#check PaperII.solution
#check PaperII.explicitModels
#check PaperII.branchModels
#print axioms PaperII.actualH
#print axioms PaperII.atH
#print axioms PaperII.model
#print axioms PaperII.fixed
#print axioms PaperII.smallP
#print axioms PaperII.smallQ
#print axioms PaperII.HighPath.joint_model
#print axioms PaperII.HighRandom.above
#print axioms PaperII.HighSecond.above
#print axioms PaperII.Product.at_index
#print axioms PaperII.main
#print axioms PaperII.qOnly
#print axioms PaperII.upperPositions
#print axioms PaperII.solution
#print axioms PaperII.explicitModels
#print axioms PaperII.branchModels
