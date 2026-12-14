import VerifiedTalmud.Catalog

namespace Talmud.DivisionLocation
open Catalog

/- SOURCE: Chullin 103b:2–3.
MODELING: Use the two reported answers of Yohanan to Lakish with the total amount fixed. The two cases differ at entry but both end divided. No conclusion on other cases. -/

def answers (p : Person) (intactEntry : Prop) (intactEnd : Prop) (liable : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (intactEntry → liable) ∧ (¬intactEntry → ¬liable) ∧ ¬intactEnd

theorem entryDiagnoses (intactEntry : Prop) (intactEnd : Prop) (liable : Prop) : answers «rabbi-yochanan-b-napacha» intactEntry intactEnd liable → (liable ↔ intactEntry) := by
  unfold answers at *
  grind

theorem endTestFails (intactEntry : Prop) (intactEnd : Prop) (liable : Prop) : answers «rabbi-yochanan-b-napacha» intactEntry intactEnd liable → ∀ b : Prop, answers «rabbi-yochanan-b-napacha» (¬intactEntry) intactEnd b → ¬(liable ↔ b) := by
  unfold answers at *
  grind

end Talmud.DivisionLocation
