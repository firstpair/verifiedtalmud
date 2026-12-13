import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 135a:11-13. Abaye cites early generations against the proposed link between maternal impurity and eighth-day status.
MODEL: Compare an unqualified equivalence with its restriction to the period after the Torah was given. No contemporary ruling.
-/
namespace Talmud.EarlierGenerations
open Catalog

def test (v : Person) (later impurity eighth : Prop) := v=«abaye» ∧ ¬later ∧ ¬impurity ∧ eighth

theorem scope (l i e : Prop) (h : test «abaye» l i e) :
    ¬(i ↔ e) ∧ (l → (i ↔ e)) := by
  simp [test] at * <;> grind

theorem characterize (l i e : Prop) (h : e) :
    test «abaye» l i e ↔ ¬(i ↔ e) ∧ (l → (i ↔ e)) := by
  simp [test] at * <;> grind

end Talmud.EarlierGenerations
