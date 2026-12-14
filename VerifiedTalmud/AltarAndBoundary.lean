import VerifiedTalmud.Catalog

namespace Talmud.AltarAndBoundary
open Catalog
set_option autoImplicit false

def answer (p : Person) (a b z : Prop) := ((p=«rabbah-b-nachmani» ∧ ¬a) ∨ (p=«rav-yosef-b-chiyya» ∧ a)) ∧ (z → (a ↔ b))

theorem difference (a b z : Prop) (x : answer «rabbah-b-nachmani» a b z ∨ answer «rav-yosef-b-chiyya» a b z) (h : a≠b) : ¬z ∧ (b ↔ answer «rabbah-b-nachmani» a b z) := by
  have distinct : «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» := by decide
  unfold answer at *
  grind

theorem openQuestion (b : Prop) : answer «rabbah-b-nachmani» False b False ∧ answer «rav-yosef-b-chiyya» True b False := by
  have distinct : «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» := by decide
  unfold answer at *
  grind

end Talmud.AltarAndBoundary
