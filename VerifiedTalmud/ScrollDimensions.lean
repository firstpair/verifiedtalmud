import VerifiedTalmud.Catalog

namespace Talmud.ScrollDimensions
open Catalog
set_option autoImplicit false

def record (p : Person) (n f : Nat) := p=«rav-huna» ∧ (n=70 ∧ f+1=n)

theorem joint (n f : Nat) (x : record «rav-huna» n f) : f+2=n+1 ∧ 2*f>n+1 := by
  unfold record at *
  grind

theorem parity (n f k : Nat) (x : record «rav-huna» n f) : 1+k≥f ↔ k≥68 := by
  unfold record at *
  grind

end Talmud.ScrollDimensions
