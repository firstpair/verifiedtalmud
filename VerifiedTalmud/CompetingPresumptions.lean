import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 53a:10-12. The two explanations of the mark lead back to Rav’s reliance on the initial presumption in doubt.
MODEL: Model retention by a benign account alone or by prior permissible status when both accounts remain live. No numerical probabilities assigned.
-/
namespace Talmud.CompetingPresumptions
open Catalog

def test (v : Person) (a b p : Prop) := v=«rav» ∧ (b ∧ (¬a ∨ p))

theorem criterion (a b : Prop) :
    test «rav» a b True ∧ ¬test «rav» a b False ↔ a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b p : Prop) (h : a ∨ b) :
    (test «rav» a b p ↔ test «rav» b a p) ↔ a ∧ b := by
  simp [test] at * <;> grind

end Talmud.CompetingPresumptions
