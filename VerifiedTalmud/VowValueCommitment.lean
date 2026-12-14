import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 108b:16-18. The corrected transmission from Rav requires explicit undertaking of the bull’s value to fix the replacement.
MODEL: Model only the three stated wordings. A value clause implies a personal undertaking. Compare initial and corrected tests for a fixed single replacement.
-/
namespace Talmud.VowValueCommitment
open Catalog

def test (v : Person) (p a c : Prop) := v=«rav» ∧ (((p → a) ∧ ((c ∧ p) ∨ (¬c ∧ a))))

theorem criterion (p a : Prop) :
    test «rav» p a False ∧ ¬test «rav» p a True ↔ a ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (p a : Prop) (h : test «rav» p a True) :
    test «rav» p a False ∧ ¬test «rav» p (¬a) False := by
  simp [test] at * <;> grind

end Talmud.VowValueCommitment
