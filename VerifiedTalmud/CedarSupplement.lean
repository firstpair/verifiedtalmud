import VerifiedTalmud.Catalog

namespace Talmud.CedarSupplement
open Catalog
set_option autoImplicit false

def species (p : Person) (n : Nat) := p=«rav-yehudah-b-yechezkel» ∧ n=4 ∨ p=«rabbah-b-rav-huna» ∧ n=10

theorem addition (k : Nat) : species «rabbah-b-rav-huna» (7+k) ↔ k=3 := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rabbah-b-rav-huna» := by decide
  unfold species at *
  grind

theorem overlap (n m j : Nat) (a : species «rav-yehudah-b-yechezkel» n) (b : species «rabbah-b-rav-huna» m) (h : j≤n) : m-j≥6 ∧ (m-j=6 ↔ j=n) := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rabbah-b-rav-huna» := by decide
  unfold species at *
  grind

end Talmud.CedarSupplement
