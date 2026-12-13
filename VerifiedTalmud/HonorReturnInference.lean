import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 114b:12-13. Rav Ashi appeals to Rabbi’s return requirement grounded in the heirs’ respect for their father.
MODEL: Model the inference using the passage’s counterfactual that in these cases, absent respect, return would not be due. A surviving independent property claim would also require return.
-/
namespace Talmud.HonorReturnInference
open Catalog

def test (v w : Person) (h i p : Prop) := v=«rav-ashi» ∧ w=«rabi» ∧ ((h → p) ∧ (i → p) ∧ (¬h → ¬p))

theorem criterion (h i p : Prop) (q : test «rav-ashi» «rabi» h i p) :
    (h ↔ p) ∧ (i → h) := by
  simp [test,«rav-ashi»,«rabi»] at * <;> grind

theorem boundary (h i p : Prop) (q : test «rav-ashi» «rabi» h i p) :
    test «rav-ashi» «rabi» False i False ↔ ¬i ∧ (h ↔ p) := by
  simp [test,«rav-ashi»,«rabi»] at * <;> grind

end Talmud.HonorReturnInference
