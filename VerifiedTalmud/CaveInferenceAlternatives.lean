import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 85a:12-13. The heavenly voice rejects a comparison of greatness as the explanation of the blocked cave.
MODEL: Let g denote the suggested ranking and s the difference in cave suffering. Test explanatory fit to an observed refusal, without inferring the actual ranking from which cause is operative.
-/
namespace Talmud.CaveInferenceAlternatives
open Catalog

def test (u g s : Prop) := (u ∧ g) ∨ (¬u ∧ s)

theorem criterion (g s : Prop) :
    test False g s ∧ ¬test True g s ↔ s ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (u s : Prop) :
    test u True s ∧ test u False s ↔ ¬u ∧ s := by
  simp [test] at * <;> grind

end Talmud.CaveInferenceAlternatives
