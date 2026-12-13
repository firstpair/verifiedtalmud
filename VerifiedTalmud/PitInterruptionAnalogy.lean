import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 29b:11-12. Mar Zutra son of Rav Mari distinguishes covering an existing pit from filling and reopening it.
MODEL: Compare full removal f with a competing rule c counting even temporary covering. Test new creation upon restoration r, excluding independent liabilities.
-/
namespace Talmud.PitInterruptionAnalogy
open Catalog

def test (c f r : Prop) := r ∧ (c ∨ f)

theorem criterion (f r : Prop) :
    test True f r ∧ ¬test False f r ↔ r ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (f g r : Prop) (h : test False f r) :
    (test False g r ↔ (g ↔ f)) := by
  simp [test] at * <;> grind

end Talmud.PitInterruptionAnalogy
