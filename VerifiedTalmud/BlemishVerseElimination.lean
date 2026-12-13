import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 14b:5-11. Rabbi Elazar’s proposed application to a private altar faces alternative uses for the verse.
MODEL: Restrict attention to the listed alternatives. Exclude the central altar and firstborn directly, then tithe via firstborn and substitution via ordinary offerings. The flag p represents the residual application.
-/
namespace Talmud.BlemishVerseElimination
open Catalog

def test (v : Person) (c b t s p : Prop) := v=«rabbi-elazar-b-pedat» ∧ ((¬c ∨ ¬b ∨ ¬(b ∧ t) ∨ ¬(c ∧ s) ∨ p))

theorem criterion (c b t s : Prop) :
    ¬test «rabbi-elazar-b-pedat» c b t s False ↔ c ∧ b ∧ t ∧ s := by
  simp [test] at * <;> grind

theorem boundary (c b : Prop) :
    test «rabbi-elazar-b-pedat» c b True True False ↔ ¬c ∨ ¬b := by
  simp [test] at * <;> grind

end Talmud.BlemishVerseElimination
