import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 3:4:9. Rav Huna contrasts personal leniency with severity toward others.
MODEL: In like cases, order degrees of stringency numerically and test a strict disparity only.
-/
namespace Talmud.AsymmetricStandards
open Catalog

def test (v : Person) (s o : Nat) := v=«rav-huna» ∧ (s<o)

theorem criterion (s o t : Nat) (h : test «rav-huna» s o) (q : test «rav-huna» o t) :
    test «rav-huna» s t ∧ s+2≤t := by
  simp [test] at * <;> grind

theorem boundary (s o : Nat) :
    ¬test «rav-huna» s o ∧ ¬test «rav-huna» o s ↔ s=o := by
  simp [test] at * <;> grind

end Talmud.AsymmetricStandards
