import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 51a:6. The first tanna allows Shabbat alone. Rabbi Yehuda adds impurity for the second Passover.
MODEL: Compare the two stated obstacles only, treating either as independently blocking unless overridden.
-/
namespace Talmud.SecondPassoverOverride
open Catalog

def test (v : Person) (sabbath impurity : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (sabbath ∨ impurity)

theorem gap (s i : Prop) :
    (test «rabbi-yehudah-b-ilai» s i ∧ ¬(s ∧ ¬i)) ↔ i := by
  simp [test] at * <;> grind

theorem mixed (s i : Prop) :
    (test «rabbi-yehudah-b-ilai» s i ∧ test «rabbi-yehudah-b-ilai» (¬s) (¬i)) ↔ ¬(s ↔ i) := by
  simp [test] at * <;> grind

end Talmud.SecondPassoverOverride
