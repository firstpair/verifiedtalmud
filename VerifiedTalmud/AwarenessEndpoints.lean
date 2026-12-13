import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 9a:2. Rabbi Yishmael’s individual offering for final awareness shifts the external goat to absence of awareness at both ends.
MODEL: Hold lack of initial awareness fixed. Compare assignment to the individual route versus the goat.
-/
namespace Talmud.AwarenessEndpoints
open Catalog

def test (v : Person) (finalAware personal : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (finalAware ↔ personal)

theorem exclusive (a : Prop) :
    ¬(test «rabbi-yishmael-b-elisha» a True ↔ test «rabbi-yishmael-b-elisha» a False) := by
  simp [test] at * <;> grind

theorem transition (a p : Prop) (h : test «rabbi-yishmael-b-elisha» a p) :
    test «rabbi-yishmael-b-elisha» (¬a) (¬p) ∧ ¬test «rabbi-yishmael-b-elisha» (¬a) p := by
  simp [test] at * <;> grind

end Talmud.AwarenessEndpoints
