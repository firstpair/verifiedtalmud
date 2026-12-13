import VerifiedTalmud.Catalog

namespace Talmud.NeilahOffset
open Catalog
set_option autoImplicit false

def evening (p : Person) (n : Nat) := p=«rav» ∧ n=7 ∨ p=«rabbi-yehoshua-b-levi» ∧ n=7+18

theorem additional (n m : Nat) (x : evening «rav» n) (y : evening «rabbi-yehoshua-b-levi» m) : m-n=18 ∧ m>n+n := by
  have distinct : «rav» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold evening at *
  grind

theorem shortfall (n k : Nat) (x : evening «rav» n) : (n+k≥18 ↔ 11≤k) ∧ ¬evening «rabbi-yehoshua-b-levi» (n+11) := by
  have distinct : «rav» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold evening at *
  grind

end Talmud.NeilahOffset
