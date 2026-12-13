import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 140a:13-14. Abaye challenges liability for mere soaking with the meat example and proposes a weekday-practice restriction.
MODEL: Compare the inferred cooking ground with a separate rabbinic concern. Assume soaking alone does not cook in the counterexample.
-/
namespace Talmud.SoakingCounterexample
open Catalog

def test (v : Person) (soaks cooks weekday : Prop) := v=«abaye» ∧ soaks ∧ ¬cooks ∧ weekday

theorem criterion (s c w : Prop) (h : test «abaye» s c w) :
    ¬(s → c) ∧ (s → w) := by
  simp [test] at * <;> grind

theorem boundary (s c w : Prop) :
    test «abaye» s c w ∨ test «abaye» s c (¬w) ↔ s ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.SoakingCounterexample
