import VerifiedTalmud.Catalog

namespace Talmud.JordanMarch
open Catalog
set_option autoImplicit false

def route (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a+b=120)

theorem minimum (a b : Nat) (h : route «rabbi-yehudah-b-ilai» a b) : 60≤a ∨ 60≤b := by
  unfold route at *
  grind

theorem limits (a b : Nat) (h : route «rabbi-yehudah-b-ilai» a b) : (a≤60 ∧ b≤60 ↔ a=b) ∧ ¬(a=0 ∧ b=0) := by
  unfold route at *
  grind

end Talmud.JordanMarch
