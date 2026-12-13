import VerifiedTalmud.Catalog

namespace Talmud.FailedCustody
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 3:5:1–3.
MODELING: Test the attempted appeal to Yohanan’s custodian rule. The disputed transfer needs a deposit actually passing to another. Keep the special terms of divorce agency separate. -/

def custody (p : Person) (appointed : Prop) (recovered : Prop) (passed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (appointed ∧ passed ∧ ¬recovered)

theorem criterion (appointed : Prop) (recovered : Prop) (passed : Prop) (h : appointed ∧ passed) : ¬custody «rabbi-yochanan-b-napacha» appointed recovered passed ↔ recovered := by
  unfold custody at *
  grind

theorem consequence (appointed : Prop) (recovered : Prop) (passed : Prop) : appointed ∧ ¬custody «rabbi-yochanan-b-napacha» appointed recovered passed ↔ appointed ∧ (recovered ∨ ¬passed) := by
  unfold custody at *
  grind

end Talmud.FailedCustody
