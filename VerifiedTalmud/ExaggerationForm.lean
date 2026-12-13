import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 24b:5-7. Abaye proposes direct assertion. Rava proposes a conditional prohibition on fruit.
MODEL: Test false assertion versus activation of the condition before deciding whether a private use of language counts.
-/
namespace Talmud.ExaggerationForm
open Catalog

def test (v : Person) (literal privateMeaning accepts : Prop) := v=«abaye» ∧ ¬(literal ∨ (privateMeaning ∧ accepts)) ∨ v=«rava» ∧ ¬(literal ∨ (privateMeaning ∧ accepts))

theorem trace (l p a : Prop) :
    test «abaye» l p a ∧ test «rava» l p a ↔ ¬l ∧ (p → ¬a) := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem objection (l p : Prop) :
    test «rava» l p False ∧ ¬test «rava» l p True ↔ ¬l ∧ p := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.ExaggerationForm
