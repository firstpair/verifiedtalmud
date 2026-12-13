import VerifiedTalmud.Catalog

namespace Talmud.OneSwallow
open Catalog
set_option autoImplicit false

def fits (p : Person) (e c : Nat) := p=«rabbi-abahu» ∧ (c≤e)

theorem combine (e a b : Nat) (h : fits «rabbi-abahu» e a) : fits «rabbi-abahu» e (a+b) ↔ b≤e-a := by
  unfold fits at *
  grind

theorem division (e a b : Nat) (x : fits «rabbi-abahu» e a) (y : fits «rabbi-abahu» e b) (z : ¬ fits «rabbi-abahu» e (a+b)) : e<a+b ∧ a+b≤2*e ∧ (e<2*a ∨ e<2*b) := by
  unfold fits at *
  grind

end Talmud.OneSwallow
