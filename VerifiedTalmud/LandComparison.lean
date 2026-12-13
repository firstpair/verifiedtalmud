import VerifiedTalmud.Catalog

namespace Talmud.LandComparison
open Catalog
set_option autoImplicit false

def praise (p : Person) (a h : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a≤h)

theorem equal (a h : Nat) (x : praise «rabbi-yochanan-b-napacha» a h) (y : h≤a) : a=h ∧ ¬praise «rabbi-yochanan-b-napacha» (a+1) h := by
  unfold praise at *
  grind

theorem superior (h : Nat) (x : 0<h) : ¬praise «rabbi-yochanan-b-napacha» (h+h) h ∧ praise «rabbi-yochanan-b-napacha» h h := by
  unfold praise at *
  grind

end Talmud.LandComparison
