import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 47b:13-15. Rabbi Shimon assigns the advantage to the seller holding money while Rav Hisda’s enactment applies symmetrically.
MODEL: Fix the stage after payment but before drawing. Compare pairs of allowed retractions for seller and buyer on the Gemara’s account of the distinction under Rabbi Yohanan.
-/
namespace Talmud.RetractionSymmetry
open Catalog

def test (v : Person) (s b : Prop) := s ∧ ((v=«shimon-bar-yochai» ∧ ¬b) ∨ (v=«rav-chisda» ∧ b))

theorem criterion (s b : Prop) :
    (test «shimon-bar-yochai» s b ∨ test «rav-chisda» s b) ↔ s ∧ ¬(test «shimon-bar-yochai» s b ∧ test «rav-chisda» s b) := by
  simp [test,«shimon-bar-yochai»,«rav-chisda»] at * <;> grind

theorem boundary (s b : Prop) (q : test «shimon-bar-yochai» s b) :
    test «rav-chisda» s (¬b) ∧ ¬test «rav-chisda» (¬s) (¬b) ∧ ¬test «shimon-bar-yochai» b s := by
  simp [test,«shimon-bar-yochai»,«rav-chisda»] at * <;> grind

end Talmud.RetractionSymmetry
