import VerifiedTalmud.Catalog

namespace Talmud.PledgedLoan
open Catalog
set_option autoImplicit false

def security (p : Person) (avoidCourt : Bool) :=
  p = «rav-yosef-b-chiyya» ∨ avoidCourt = true

theorem ambiguous (a : Bool) :
    (security «rav-yosef-b-chiyya» a ↔ security «rabbah-b-nachmani» a) ↔ a = true := by
  simp [security,show «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» by decide]

theorem inference_fails (f : Prop → Prop) :
    ¬∀ a : Bool, f (security «rav-yosef-b-chiyya» a) ∧ ¬f (security «rabbah-b-nachmani» a) := by
  intro h
  have pair := h true
  simp [security] at pair

end Talmud.PledgedLoan
