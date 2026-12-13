import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 7:1:6. Rabbi Abba of Carthage compares one versus two days of work and one versus two sela in wages.
MODEL: Model the uncontested first unit collectible without oath and either possible extension to the second unit, leaving the dispute undecided. Use positive unit value u, total unconditionally available c, and residual r.
-/
namespace Talmud.DisputedSecondUnit
open Catalog

def test (v : Person) (u c r : Nat) := v=«rebbi-abba-from-carthage» ∧ (0<u ∧ (c=u ∨ c=2*u) ∧ c+r=2*u)

theorem criterion (u c r : Nat) (q : test «rebbi-abba-from-carthage» u c r) :
    (r=0 ↔ u<c) ∧ (r=u ↔ c=u) := by
  simp [test] at * <;> grind

theorem boundary (u c r x y : Nat) (q : test «rebbi-abba-from-carthage» u c r) (h : test «rebbi-abba-from-carthage» u x y) (k : c<x) :
    x-c=u ∧ r-y=u := by
  simp [test] at * <;> grind

end Talmud.DisputedSecondUnit
