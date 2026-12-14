import VerifiedTalmud.Catalog

namespace Talmud.PersonalCredibilityLimit
open Catalog
set_option autoImplicit false

def scope (p : Person) (q s c : Prop) := p=«rav-yosef-b-chiyya» ∧ ((c → q ∧ s))

theorem outside (q s c : Prop) (h : scope «rav-yosef-b-chiyya» q s c) (k : ¬q ∨ ¬s) : ¬c := by
  unfold scope at *
  grind

theorem strict (q s : Prop) : (scope «rav-yosef-b-chiyya» q s True ↔ q ∧ s) ∧ scope «rav-yosef-b-chiyya» q s False := by
  unfold scope at *
  grind

end Talmud.PersonalCredibilityLimit
