import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 8:1:3. Rabbi Huna replies to the objection about the second verbal analogy for forbidden benefit.
MODEL: Let the first and last derivations be independent alternatives. Require the second analogy to have both a verbal link and the defended premise about its source. Test available support without deciding the readings.
-/
namespace Talmud.BenefitAnalogyFallbacks
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rebbi-huna» ∧ ((a ∨ b ∧ c ∨ d))

theorem criterion (a b d : Prop) :
    test «rebbi-huna» a b True d ∧ ¬test «rebbi-huna» a b False d ↔ b ∧ ¬a ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) (q : test «rebbi-huna» a b c d) (k : ¬b) :
    test «rebbi-huna» a False False d ∧ (¬a → d) := by
  simp [test] at * <;> grind

end Talmud.BenefitAnalogyFallbacks
