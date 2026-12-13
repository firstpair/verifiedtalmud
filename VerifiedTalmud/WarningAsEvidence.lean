import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 91b:4-6. Rava draws a negative inference from the visitor’s warning. The discussion supplies an alternative motive.
MODEL: Test the inference conditional on its behavioral premise. The alternative can explain a warning even on the rejected hypothesis.
-/
namespace Talmud.WarningAsEvidence
open Catalog

def test (v : Person) (wrong warning alternative : Prop) := v=«rava» ∧ (wrong → (¬warning ∨ alternative))

theorem criterion (w a : Prop) (h : test «rava» w True a) :
    (w → a) ∧ (¬a → ¬w) := by
  simp [test] at * <;> grind

theorem boundary :
    test «rava» True True True ∧ test «rava» False True False ∧ ¬test «rava» True True False := by
  simp [test] at * <;> grind

end Talmud.WarningAsEvidence
