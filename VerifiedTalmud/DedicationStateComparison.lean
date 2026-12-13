import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 3:6:4. Rabbi Hila compares the condition at dedication with the condition at redemption.
MODEL: Use dead versus living as the status comparison in the two examples. Exclude revival and model eligibility under the analogy alone, without deciding all appraisal rules.
-/
namespace Talmud.DedicationStateComparison
open Catalog

def test (v : Person) (d r : Prop) := v=«rabbi-ila-jerusalem» ∧ ((d → r) ∧ (d ↔ r))

theorem criterion (d r : Prop) (q : d → r) :
    ¬test «rabbi-ila-jerusalem» d r ↔ ¬d ∧ r := by
  simp [test] at * <;> grind

theorem boundary (d r : Prop) (q : test «rabbi-ila-jerusalem» d r) :
    test «rabbi-ila-jerusalem» True r ↔ d ∧ test «rabbi-ila-jerusalem» d True := by
  simp [test] at * <;> grind

end Talmud.DedicationStateComparison
