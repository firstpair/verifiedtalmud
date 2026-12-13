import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:2:8. Rabbi Eleazar distinguishes cooking other things from being cooked through other things.
MODEL: Track only this objection. Model each of two contacts by independent propositions for incoming and outgoing heat, with no inference to overall fitness.
-/
namespace Talmud.RoastDirection
open Catalog

def test (v : Person) (incoming _outgoing : Prop) := v=«rabbi-elazar-b-pedat» ∧ ¬incoming

theorem asymmetry (i o : Prop) :
    (test «rabbi-elazar-b-pedat» i o ∧ ¬test «rabbi-elazar-b-pedat» o i) ↔ ¬i ∧ o := by
  simp [test] at * <;> grind

theorem mixed (i o j p : Prop) :
    (test «rabbi-elazar-b-pedat» (i ∨ j) (o ∨ p) ∧ ¬test «rabbi-elazar-b-pedat» (o ∨ p) (i ∨ j)) ↔ test «rabbi-elazar-b-pedat» i o ∧ test «rabbi-elazar-b-pedat» j p ∧ (o ∨ p) := by
  simp [test] at * <;> grind

end Talmud.RoastDirection
