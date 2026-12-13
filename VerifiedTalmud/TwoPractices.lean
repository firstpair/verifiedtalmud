import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 16b:17. Rabbi Elazar pairs Shema and prayer in his reading of the verse.
MODEL: Compare satisfaction of the joint antecedent across occasions. Make no inference about reward when a premise fails.
-/
namespace Talmud.TwoPractices
open Catalog

def test (v : Person) (shema prayer : Prop) := v=«rabbi-elazar-b-pedat» ∧ shema ∧ prayer

theorem pool (a b c d : Prop) :
    (test «rabbi-elazar-b-pedat» (a ∨ c) (b ∨ d) ∧ ¬test «rabbi-elazar-b-pedat» a b ∧ ¬test «rabbi-elazar-b-pedat» c d) ↔ (a ∧ ¬b ∧ ¬c ∧ d) ∨ (¬a ∧ b ∧ c ∧ ¬d) := by
  simp [test] at * <;> grind

theorem strength (a b : Prop) (h : test «rabbi-elazar-b-pedat» a b) :
    ¬test «rabbi-elazar-b-pedat» (¬a) b ∧ ¬test «rabbi-elazar-b-pedat» a (¬b) := by
  simp [test] at * <;> grind

end Talmud.TwoPractices
