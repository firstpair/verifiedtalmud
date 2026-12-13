import VerifiedTalmud.Catalog

namespace Talmud.CoverMinimum
open Catalog
set_option autoImplicit false

def analogy (p : Person) (u f c : Nat) := p=«rav-huna» ∧ (u≤f ∧ f=c)

theorem bound (u f c : Nat) (x : analogy «rav-huna» u f c) : u≤c ∧ (c=u ↔ f=u) := by
  unfold analogy at *
  grind

theorem indeterminacy (u : Nat) : analogy «rav-huna» u u u ∧ analogy «rav-huna» u (u+1) (u+1) ∧ ¬ analogy «rav-huna» u u (u+1) := by
  unfold analogy at *
  grind

end Talmud.CoverMinimum
