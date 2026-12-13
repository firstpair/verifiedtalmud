import VerifiedTalmud.Catalog

namespace Talmud.UpperCourtyard
open Catalog
set_option autoImplicit false

def start (p : Person) (l h x : Nat) := l<h ∧ (p=«rav-huna» ∧ x=h ∨ p=«rav-chisda» ∧ x=l)

theorem gap (l h x y : Nat) (a : start «rav-huna» l h x) (b : start «rav-chisda» l h y) : y<x ∧ x-y=h-l := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold start at *
  grind

theorem strip (l h x y k : Nat) (a : start «rav-huna» l h x) (b : start «rav-chisda» l h y) : y≤k ∧ k<x ↔ l≤k ∧ k<h := by
  have distinct : «rav-huna» ≠ «rav-chisda» := by decide
  unfold start at *
  grind

end Talmud.UpperCourtyard
