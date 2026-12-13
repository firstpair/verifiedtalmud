import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 106a:16-18. Rava limits Rav’s exemption to an alleged loss with witnesses but no admission. Rav Ashi challenges this reconstruction.
MODEL: Hold the oath fixed. Treat theft and loss as exhaustive alternatives and test only Rava’s suggested scope.
-/
namespace Talmud.OathRestriction
open Catalog

def test (v : Person) (theft admitted witnessed : Prop) := v=«rava» ∧ ¬theft ∧ ¬admitted ∧ witnessed

theorem distinguish (a w : Prop) :
    ¬(test «rava» False a w ↔ test «rava» True a w) ↔ w ∧ ¬a := by
  simp [test] at * <;> grind

theorem evidence (t w : Prop) :
    (test «rava» t False w ∧ ¬test «rava» t True w) ↔ ¬t ∧ w := by
  simp [test] at * <;> grind

end Talmud.OathRestriction
