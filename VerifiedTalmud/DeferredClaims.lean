import VerifiedTalmud.Catalog

namespace Talmud.DeferredClaims
open Catalog
set_option autoImplicit false

def claims (p : Person) (n : Nat) (z b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (n=100 ∧ (z ∧ b → n≤1))

theorem scope (n : Nat) (z b : Prop) (x : claims «rabbi-yochanan-b-napacha» n z b) : (z → ¬b) ∧ (b → ¬z) ∧ 1<n := by
  unfold claims at *
  grind

theorem limited (n : Nat) (x : claims «rabbi-yochanan-b-napacha» n True False) : claims «rabbi-yochanan-b-napacha» n False True ∧ ¬claims «rabbi-yochanan-b-napacha» n True True ∧ n-1=99 := by
  unfold claims at *
  grind

end Talmud.DeferredClaims
