import VerifiedTalmud.Catalog

namespace Talmud.AccusationEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 2:10:3.
MODELING: Yose challenges Rav’s witnessed reading because it would preclude retention even in the alternative divorce case. Test only the proposed evidentiary implication. -/

def accusationEvidence (p : Person) (witnessed : Prop) (other : Prop) (retention : Prop) := p=rav ∧ (witnessed → other → ¬retention)

theorem criterion (witnessed : Prop) : accusationEvidence rav witnessed True True ↔ ¬witnessed := by
  unfold accusationEvidence at *
  grind

theorem consequence : accusationEvidence rav True True False ∧ accusationEvidence rav False True False := by
  unfold accusationEvidence at *
  grind

end Talmud.AccusationEvidence
