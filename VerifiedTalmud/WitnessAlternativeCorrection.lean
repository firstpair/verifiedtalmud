import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 46a:9-10. The Gemara reads the two outcomes as alternatives when witnesses come on their own.
MODEL: Restrict to the text’s two adjudicated possibilities. Let t denote testimony upheld, a liability of the accused and w liability of the witnesses. Keep the separate exemption of the husband fixed.
-/
namespace Talmud.WitnessAlternativeCorrection
open Catalog

def test (t a w : Prop) := (a ↔ t) ∧ (w ↔ ¬t)

theorem criterion (t a w : Prop) (h : test t a w) :
    (a ∨ w) ∧ ¬(a ∧ w) := by
  simp [test] at * <;> grind

theorem boundary (a w : Prop) :
    test True a w ∨ test False a w ↔ ¬(a ↔ w) := by
  simp [test] at * <;> grind

end Talmud.WitnessAlternativeCorrection
