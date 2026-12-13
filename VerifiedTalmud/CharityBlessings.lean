import VerifiedTalmud.Catalog

namespace Talmud.CharityBlessings
open Catalog
set_option autoImplicit false

def blessings (p : Person) (o u n : Nat) := p=«rabbi-yitzhak» ∧ (o≤6 ∧ n+o=6+11 ∧ u=11)

theorem unionSize (o u n : Nat) (h : blessings «rabbi-yitzhak» o u n) : u≤n ∧ n≤17 ∧ (n=17 ↔ o=0) := by
  unfold blessings at *
  grind

theorem increment (o u n : Nat) (h : blessings «rabbi-yitzhak» o u n) : 5≤n-6 ∧ (n-6=5 ↔ o=6) := by
  unfold blessings at *
  grind

end Talmud.CharityBlessings
