import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 13a:22. Abaye invokes the contrast between open and sealed casks in peace and in war.
MODEL: In the analogy the concern arises only for an open cask and only where time is available. Compare the two environments, without importing the conclusion into other contexts.
-/
namespace Talmud.TroopOpportunityAnalogy
open Catalog

def test (v : Person) (o t : Prop) := v=«abaye» ∧ (o ∧ t)

theorem criterion (o t : Prop) :
    (test «abaye» o t ↔ test «abaye» (¬o) t) ↔ ¬t := by
  simp [test] at * <;> grind

theorem boundary (o t : Prop) :
    ¬test «abaye» o t ∧ (test «abaye» True t ∨ test «abaye» o True) ↔ (o ↔ ¬t) := by
  simp [test] at * <;> grind

end Talmud.TroopOpportunityAnalogy
