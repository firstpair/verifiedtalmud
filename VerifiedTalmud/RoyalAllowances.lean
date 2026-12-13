import VerifiedTalmud.Catalog

namespace Talmud.RoyalAllowances
open Catalog
set_option autoImplicit false

def scrolls (p : Person) (k : Prop) (n : Nat) := p=«rava» ∧ (1≤n ∧ (k → 2≤n))

theorem difference (n : Nat) : (scrolls «rava» False n ∧ ¬scrolls «rava» True n) ↔ n=1 := by
  unfold scrolls at *
  grind

theorem addition (n : Nat) (x : scrolls «rava» False n) : scrolls «rava» True (n+1) ∧ (¬scrolls «rava» True n ↔ n=1) := by
  unfold scrolls at *
  grind

end Talmud.RoyalAllowances
