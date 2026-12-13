import VerifiedTalmud.Catalog

namespace Talmud.FistfulDivision
open Catalog
set_option autoImplicit false

def parts (p : Person) (a b n : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (0<n ∧ n≤a ∧ n≤b)

theorem minimum (a b n : Nat) (x : parts «rabbi-yehoshua-b-levi» a b n) : 2*n≤a+b ∧ (a+b=2*n ↔ a=n ∧ b=n) := by
  unfold parts at *
  grind

theorem transfer (a b n k : Nat) (x : parts «rabbi-yehoshua-b-levi» a b n) : (parts «rabbi-yehoshua-b-levi» (a+k) (b-k) n ↔ k≤b-n) := by
  unfold parts at *
  grind

end Talmud.FistfulDivision
