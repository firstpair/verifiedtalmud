import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 8b:11. Rabbah bar Sheila compares a rainy day to judgment and Amemar gives the need for rain as a counterweight.
MODEL: Model the argument for praying for cancellation as requiring both hardship and lack of public need. This formalizes the stated counterfactual, not a weather prescription.
-/
namespace Talmud.RainCancellationCounterfactual
open Catalog

def test (v w : Person) (h n : Prop) := v=«rabba-bar-sheila» ∧ w=«amemar» ∧ (h ∧ ¬n)

theorem criterion (h n : Prop) :
    test «rabba-bar-sheila» «amemar» h n ∨ test «rabba-bar-sheila» «amemar» h (¬n) ↔ h := by
  simp [test,«rabba-bar-sheila»,«amemar»] at * <;> grind

theorem boundary (h n a b : Prop) (q : test «rabba-bar-sheila» «amemar» h n) :
    test «rabba-bar-sheila» «amemar» (h ∨ a) (n ∨ b) ↔ ¬b := by
  simp [test,«rabba-bar-sheila»,«amemar»] at * <;> grind

end Talmud.RainCancellationCounterfactual
