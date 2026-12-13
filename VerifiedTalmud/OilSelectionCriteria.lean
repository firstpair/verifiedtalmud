import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 23a:4. Rabbi Yehoshua ben Levi prefers olive oil among acceptable oils and Abaye reports a switch from duration to clarity.
MODEL: Compare sesame and olive oil by strict preferences. Let s favor sesame for duration, o favor olive for clarity and c select clarity. Exclude ties. No inference that the nonpreferred oil is invalid.
-/
namespace Talmud.OilSelectionCriteria
open Catalog

def test (v w : Person) (s o c : Prop) := v=«rabbi-yehoshua-b-levi» ∧ w=«abaye» ∧ ((c ∧ o) ∨ (¬c ∧ ¬s))

theorem criterion (s o : Prop) :
    (¬test «rabbi-yehoshua-b-levi» «abaye» s o False ∧ test «rabbi-yehoshua-b-levi» «abaye» s o True) ↔ s ∧ o := by
  simp [test,«rabbi-yehoshua-b-levi»,«abaye»] at * <;> grind

theorem boundary (s o c : Prop) :
    (test «rabbi-yehoshua-b-levi» «abaye» s o c ↔ test «rabbi-yehoshua-b-levi» «abaye» s o (¬c)) ↔ ¬(s ↔ o) := by
  simp [test,«rabbi-yehoshua-b-levi»,«abaye»] at * <;> grind

end Talmud.OilSelectionCriteria
