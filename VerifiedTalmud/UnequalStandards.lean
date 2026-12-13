import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 21b:9. Rabbi Zerika reports Rav Huna’s contrast of self-leniency with strictness toward others.
MODEL: Represent strictness in comparable cases by a common ordered scale, extending the binary contrast.
-/
namespace Talmud.UnequalStandards
open Catalog

def test (v : Person) (self other : Nat) := v=«rav-huna» ∧ self<other

theorem chain (a b c : Nat) (h : test «rav-huna» a b) (k : test «rav-huna» b c) :
    test «rav-huna» a c ∧ c-a≥2 := by
  simp [test] at * <;> omega

theorem parity (a b : Nat) :
    (¬test «rav-huna» a b ∧ ¬test «rav-huna» b a) ↔ a=b := by
  simp [test] at * <;> omega

end Talmud.UnequalStandards
