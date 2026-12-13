import VerifiedTalmud.Catalog

namespace Talmud.PearlyPair
open Catalog
set_option autoImplicit false

def evening (p : Person) (n : Nat) (w : Prop) := p=«rabbi-yochanan-b-napacha» ∧ w ∧ n=2

theorem drop (n : Nat) (w : Prop) (x : 1≤n) (y : n≤2) (h : ¬evening «rabbi-yochanan-b-napacha» n w) : (w → n=1) ∧ (n=2 → ¬w) := by
  unfold evening at *
  grind

theorem pair (a b : Nat) (w : Prop) (x : 0<a) (y : 0<b) : evening «rabbi-yochanan-b-napacha» (a+b) w ↔ a=1 ∧ b=1 ∧ w := by
  unfold evening at *
  grind

end Talmud.PearlyPair
