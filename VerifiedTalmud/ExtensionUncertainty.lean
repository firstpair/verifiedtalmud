import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 45a:11-12. Rava distinguishes natural extension from one imposed by force, leaving voluntary strain under debate.
MODEL: Test two possible treatments of the disputed self-induced extension without settling that question. Assume an otherwise qualifying case with no additional grounds of invalidity.
-/
namespace Talmud.ExtensionUncertainty
open Catalog

def test (v : Person) (e s b : Prop) := v=«rava» ∧ (¬e ∧ (¬s ∨ b))

theorem criterion (e s : Prop) :
    test «rava» e s True ∧ ¬test «rava» e s False ↔ ¬e ∧ s := by
  simp [test] at * <;> grind

theorem boundary (e s b : Prop) (h : ¬test «rava» e s b) :
    test «rava» False s b ↔ e ∧ (¬s ∨ b) := by
  simp [test] at * <;> grind

end Talmud.ExtensionUncertainty
