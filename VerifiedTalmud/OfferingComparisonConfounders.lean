import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 40b:8-11. The cross-comparison avoids the two special common features of the earlier pairs.
MODEL: For otherwise suitable examples test whether both offerings share inner service or both address specified transgressions. Passing this test does not prove the whole analogy.
-/
namespace Talmud.OfferingComparisonConfounders
open Catalog

def test (i s j t : Prop) := ¬(i ∧ j) ∧ ¬(s ∧ t)

theorem criterion (i j s t : Prop) (h : test i s j t) (p : i ∨ s) (q : j ∨ t) :
    (i ∧ t ∧ ¬s ∧ ¬j) ∨ (s ∧ j ∧ ¬i ∧ ¬t) := by
  simp [test] at * <;> grind

theorem boundary (i s : Prop) :
    test i s i s ↔ ¬i ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.OfferingComparisonConfounders
