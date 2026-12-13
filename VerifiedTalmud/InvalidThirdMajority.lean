import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 20a:8. Rav Huna cites Rav Asi’s invalid case despite a two-thirds remainder.
MODEL: Use a common discrete measure to test whether a larger qualifying portion could alone suffice. Compare only the reported one-third deviation followed by two qualifying thirds.
-/
namespace Talmud.InvalidThirdMajority
open Catalog

def test (v : Person) (d q t : Nat) := v=«rav-huna» ∧ (0<d ∧ q=2*d ∧ t=d+q)

theorem criterion (d q t : Nat) (h : test «rav-huna» d q t) :
    t<2*q ∧ 3*q=2*t := by
  simp [test] at * <;> grind

theorem boundary (d q t x : Nat) (h : test «rav-huna» d q t) :
    (2*(q-x)>t ↔ 2*x<d) := by
  simp [test] at * <;> omega

end Talmud.InvalidThirdMajority
