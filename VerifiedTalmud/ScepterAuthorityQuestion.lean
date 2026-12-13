import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 11b:3. Rabbi Hiyya distinguishes the patriarch’s teaching office from the Babylonian scepter in answering Rabbi’s offering question.
MODEL: Let s and t denote coercive and teaching authority. Compare the scepter requirement with a proposed eligibility test accepting either. Hold other conditions fixed.
-/
namespace Talmud.ScepterAuthorityQuestion
open Catalog

def test (v w : Person) (s t b : Prop) := v=«rabi» ∧ w=«rabbi-chiyya» ∧ (s ∨ b ∧ t)

theorem criterion (s t : Prop) :
    test «rabi» «rabbi-chiyya» s t True ∧ ¬test «rabi» «rabbi-chiyya» s t False ↔ t ∧ ¬s := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

theorem boundary (s t : Prop) (q : test «rabi» «rabbi-chiyya» s t False) :
    test «rabi» «rabbi-chiyya» s (¬t) False ∧ test «rabi» «rabbi-chiyya» s (¬t) True := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

end Talmud.ScepterAuthorityQuestion
