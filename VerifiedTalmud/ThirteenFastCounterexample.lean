import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 2:1:12. Rabbi Berekhiah contrasts thirteen unsuccessful fasts with his teaching about repentance and immediate rain.
MODEL: Test the logical force of the homily, not a causal law of weather. Let a proposed numeric threshold guarantee repentance, and repentance imply rain.
-/
namespace Talmud.ThirteenFastCounterexample
open Catalog

def test (v : Person) (p r : Prop) (t x : Nat) := v=«rabbi-berekhyah» ∧ ((t≤x → p) ∧ (p → r))

theorem criterion (p : Prop) (k : Nat) :
    test «rabbi-berekhyah» p False k 13 ↔ ¬p ∧ 13<k := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) (x r : Nat) (h : test «rabbi-berekhyah» p False r x) :
    ¬test «rabbi-berekhyah» True False r x ∧ x<r := by
  simp [test] at * <;> grind

end Talmud.ThirteenFastCounterexample
