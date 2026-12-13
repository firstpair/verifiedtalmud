import VerifiedTalmud.Catalog

namespace Talmud.SingleWitnessSymmetry
open Catalog

/- SOURCE: Yevamot 94a:5–6.
MODELING: Compare two applications of the proposed inference from self-disqualification to an outside witness. Keep the alternative speaker traditions separate and test a proposed asymmetry in leniency. -/

def first (selfWoman : Prop) (witnessWoman : Prop) := ¬selfWoman → witnessWoman

def second (selfMan : Prop) (witnessMan : Prop) := ¬selfMan → witnessMan

theorem symmetricCost (selfWoman : Prop) (selfMan : Prop) (witnessWoman : Prop) (witnessMan : Prop) : ¬selfWoman → ¬selfMan → first selfWoman witnessWoman → second selfMan witnessMan → witnessWoman ∧ witnessMan := by
  unfold first second at *
  grind

theorem whereSpecialGroundsMatter (selfWoman : Prop) (selfMan : Prop) (witnessWoman : Prop) (witnessMan : Prop) : witnessWoman → ¬witnessMan → first selfWoman witnessWoman ∧ (¬second selfMan witnessMan ↔ ¬selfMan) := by
  unfold first second at *
  grind

end Talmud.SingleWitnessSymmetry
