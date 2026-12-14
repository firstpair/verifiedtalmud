import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 40b:5-7. Rav Pappa traces a conclusion about Rava’s gift ruling to inference, and the passage distinguishes compulsion.
MODEL: Test invalidity through manifest coercion or the proposed independent effect of a hidden gift. Allow a switch to reject the generalization.
-/
namespace Talmud.ConcealedGiftInference
open Catalog

def test (v w : Person) (c h g : Prop) := v=«rav-pappa» ∧ w=«rava» ∧ (c ∨ h ∧ g)

theorem criterion (c h : Prop) :
    test «rav-pappa» «rava» c h True ∧ ¬test «rav-pappa» «rava» c h False ↔ ¬c ∧ h := by
  simp [test,«rav-pappa»,«rava»] at * <;> grind

theorem boundary (c g : Prop) :
    (test «rav-pappa» «rava» c True g ↔ test «rav-pappa» «rava» c False g) ↔ c ∨ ¬g := by
  simp [test,«rav-pappa»,«rava»] at * <;> grind

end Talmud.ConcealedGiftInference
