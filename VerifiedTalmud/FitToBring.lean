import VerifiedTalmud.Catalog

namespace Talmud.FitToBring
open Catalog
set_option autoImplicit false

def eligibility (p : Person) (b f l : Prop) := p=«rav-yosef-b-chiyya» ∧ ((l → f) ∧ (f → b))

theorem unborn (b f l : Prop) (h : eligibility «rav-yosef-b-chiyya» b f l) (x : ¬b) : ¬f ∧ ¬l := by
  unfold eligibility at *
  grind

theorem after (b : Prop) (x : b) : eligibility «rav-yosef-b-chiyya» b False False ∧ eligibility «rav-yosef-b-chiyya» b True True := by
  unfold eligibility at *
  grind

end Talmud.FitToBring
