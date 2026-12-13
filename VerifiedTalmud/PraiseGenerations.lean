import VerifiedTalmud.Catalog

namespace Talmud.PraiseGenerations
open Catalog
set_option autoImplicit false

def blocks (p : Person) (a b c : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (a=10 ∧ b=10 ∧ a+b+c=26)

theorem tail (a b c : Nat) (h : blocks «rabbi-yehoshua-b-levi» a b c) : c=6 ∧ c<a ∧ c<b := by
  unfold blocks at *
  grind

theorem overlap (a b c k : Nat) (x : blocks «rabbi-yehoshua-b-levi» a b c) : (a+b+c-k=26 ↔ k=0) ∧ (k≤26 → 26-(a+b+c-k)=k) := by
  unfold blocks at *
  grind

end Talmud.PraiseGenerations
