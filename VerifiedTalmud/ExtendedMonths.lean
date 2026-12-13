import VerifiedTalmud.Catalog

namespace Talmud.ExtendedMonths
open Catalog
set_option autoImplicit false

def within (p : Person) (f y : Nat) := p=«rav-huna» ∧ f≤8 ∧ y=348+f

theorem bound (f y : Nat) (h : within «rav-huna» f y) : y≤356 ∧ (y=356 ↔ f=8) := by
  unfold within at *
  grind

theorem extend (f y k : Nat) (h : within «rav-huna» f y) : within «rav-huna» (f+k) (y+k) ↔ k≤356-y := by
  unfold within at *
  grind

end Talmud.ExtendedMonths
