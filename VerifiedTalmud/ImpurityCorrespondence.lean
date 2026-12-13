import VerifiedTalmud.Catalog

namespace Talmud.ImpurityCorrespondence
open Catalog

/- SOURCE: Nazir 56b:10–11.
MODELING: Keep the two directions of Joshua's rule through the omitted middle link. Compare two corpse-impurity cases under the same report. Entry denotes liability on entering. -/

def test (p : Person) (shaves : Prop) (entry : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (shaves → entry) ∧ (¬shaves → ¬entry)

theorem recoveringTheCondition (shaves : Prop) (entry : Prop) : test «rabbi-yehoshua-b-hananyah» shaves entry → (entry → shaves) ∧ (¬entry → ¬shaves) := by
  unfold test at *
  grind

theorem identicalPartitions (shaves : Prop) (entry otherShaves otherEntry : Prop) : test «rabbi-yehoshua-b-hananyah» shaves entry → test «rabbi-yehoshua-b-hananyah» otherShaves otherEntry → ((entry ↔ otherEntry) ↔ (shaves ↔ otherShaves)) := by
  unfold test at *
  grind

end Talmud.ImpurityCorrespondence
