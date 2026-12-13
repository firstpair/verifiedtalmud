import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 23a:3-5. The Rabbis prefer an analogy free on one side to an unfree one when neither is refuted.
MODEL: Model a competition between exactly two exclusive candidates ranked only after testing objections. The extension to a sole surviving candidate is explicit.
-/
namespace Talmud.FreeAnalogyTieBreak
open Catalog

def test (f a b : Prop) := (f ∧ ¬a ∨ ¬f ∧ a ∧ ¬b)

theorem criterion (a b : Prop) :
    test True a b ∨ test False a b ↔ ¬(a ∧ b) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (h : test False a b) :
    ¬test True a b ∧ test True False b ∧ ¬test False False b := by
  simp [test] at * <;> grind

end Talmud.FreeAnalogyTieBreak
