import VerifiedTalmud.Catalog

namespace Talmud.BridalProof
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 7:8:1–2.
MODELING: Compare Rav’s distinction between prior and newly developed defects with the major-defect qualification for new cases. Leave the result for earlier defects under Rabban Shimon ben Gamliel open as an input. The specific kopeah case is not needed. -/

def compel (p : Person) (newly major priorPolicy : Prop) :=
 (p=rav ∧ newly) ∨ (p=«rabban-shimon-b-gamliel-(ii)» ∧ ((newly ∧ major) ∨ (¬newly ∧ priorPolicy)))

theorem contrast (n m e : Prop) : compel rav n m e ∧ ¬compel «rabban-shimon-b-gamliel-(ii)» n m e ↔ n ∧ ¬m := by
  have ne : rav ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold compel; grind

theorem robust (n m : Prop) : (∀ e, compel rav n m e ↔ compel «rabban-shimon-b-gamliel-(ii)» n m e) ↔ n ∧ m := by
  have ne : rav ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold compel
  constructor
  · intro h; have a := h True; have b := h False; grind
  · grind

end Talmud.BridalProof
