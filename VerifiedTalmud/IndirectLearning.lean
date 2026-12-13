import VerifiedTalmud.Catalog

namespace Talmud.IndirectLearning
open Catalog

/- SOURCE: Temurah 21b:1–2.
MODELING: Yohanan’s restriction on second-order derivations is tested by applying sacred status to source or target. Identifying the two steps as one avoids either version. -/

def indirectLearning (p : Person) (sourceSacred : Prop) (targetSacred : Prop) (oneStep : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬oneStep ∧ sourceSacred ∧ ¬targetSacred)

theorem criterion (oneStep : Prop) : indirectLearning «rabbi-yochanan-b-napacha» True False oneStep ↔ ¬oneStep := by
  unfold indirectLearning at *
  grind

theorem consequence (sourceSacred : Prop) (targetSacred : Prop) (oneStep : Prop) (h : sourceSacred ↔ targetSacred) : ¬indirectLearning «rabbi-yochanan-b-napacha» sourceSacred targetSacred oneStep := by
  unfold indirectLearning at *
  grind

end Talmud.IndirectLearning
