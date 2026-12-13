import VerifiedTalmud.Catalog

namespace Talmud.UnplantedFence
open Catalog
set_option autoImplicit false

def appeal (p : Person) (e l c : Prop) := p=«rav-pappi» ∧ ((c → l) ∧ (c → e))

theorem noGround (e l c : Prop) (x : appeal «rav-pappi» e l c) (h : ¬l ∨ ¬e) : ¬c := by
  unfold appeal at *
  grind

theorem insufficiency (e : Prop) (h : e) : appeal «rav-pappi» e True True ∧ appeal «rav-pappi» e True False := by
  unfold appeal at *
  grind

end Talmud.UnplantedFence
