import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 40a:6. Rabbah and Rav Yosef restrict advance declarations while Abaye and Rava extend them to compliant parties.
MODEL: Assume an otherwise eligible transaction and ask whether the compliance screen is passed. Separate this screen from proof of actual duress.
-/
namespace Talmud.ComplianceDeclarationGap
open Catalog

def test (v w : Person) (e c : Prop) := e ∧ ((v=«rabbah-b-nachmani» ∧ w=«rav-yosef-b-chiyya» ∧ ¬c) ∨ (v=«abaye» ∧ w=«rava»))

theorem criterion (e c : Prop) :
    test «abaye» «rava» e c ∧ ¬test «rabbah-b-nachmani» «rav-yosef-b-chiyya» e c ↔ e ∧ c := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»,«abaye»,«rava»] at * <;> grind

theorem boundary (e c : Prop) (q : ¬test «rabbah-b-nachmani» «rav-yosef-b-chiyya» e c) :
    (test «rabbah-b-nachmani» «rav-yosef-b-chiyya» e (¬c) ↔ test «abaye» «rava» e c) := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»,«abaye»,«rava»] at * <;> grind

end Talmud.ComplianceDeclarationGap
