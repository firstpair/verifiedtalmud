import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 24b:4. Rav Huna objects to preferring Samuel by initial stringency because that verdict also yields a later leniency.
MODEL: Record only the two compared effects of recognizing the birth category, early restriction and later permission. No claim about other sources of impurity.
-/
namespace Talmud.InitialStringencyReversal
open Catalog

def test (v : Person) (i p : Prop) := (v=«rav-huna» ∧ ¬i ∧ ¬p) ∨ (v=«shmuel-(amora)» ∧ i ∧ p)

theorem criterion (i p : Prop) (q : test «rav-huna» i p ∨ test «shmuel-(amora)» i p) :
    (i ↔ p) ∧ ¬(i ∧ ¬p) := by
  simp [test,«rav-huna»,«shmuel-(amora)»] at * <;> grind

theorem boundary (i p : Prop) (q : test «shmuel-(amora)» i p) :
    test «rav-huna» (¬i) (¬p) ∧ ¬test «rav-huna» (¬i) p := by
  simp [test,«rav-huna»,«shmuel-(amora)»] at * <;> grind

end Talmud.InitialStringencyReversal
