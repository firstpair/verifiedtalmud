import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 48b:10. Rabbi Ishmael’s a fortiori inference is accompanied by an alternative in his name from the shared language of giving.
MODEL: Hold the meal blessing fixed and mark acceptance of the inference a or the verbal parallel p. Either is sufficient for the Torah blessing b. These are grounds for the duty without an exhaustiveness assumption.
-/
namespace Talmud.TorahBlessingRoutes
open Catalog

def test (v : Person) (a p b : Prop) := v=«rabbi-yishmael-b-elisha» ∧ ((a → b) ∧ (p → b))

theorem criterion (a p : Prop) :
    ¬test «rabbi-yishmael-b-elisha» a p False ↔ a ∨ p := by
  simp [test] at * <;> grind

theorem boundary (a p : Prop) :
    ¬test «rabbi-yishmael-b-elisha» False p False ∧ ¬test «rabbi-yishmael-b-elisha» a False False ↔ a ∧ p := by
  simp [test] at * <;> grind

end Talmud.TorahBlessingRoutes
