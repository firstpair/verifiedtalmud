import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 22a:25-27. Rav Pappa invokes minority and Rav Huna son of Rav Yehoshua the possibility of prior payment.
MODEL: For minor orphans only, compare delay under each concern. Admission of debt or death while under the court’s sanction separately removes the factual doubt in the proposed cases.
-/
namespace Talmud.OrphanDebtEvidence
open Catalog

def test (v : Person) (a d : Prop) := v=«rav-pappa» ∨ v=«rav-huna-b-r-yehoshua» ∧ ¬a ∧ ¬d

theorem criterion (a d : Prop) :
    test «rav-pappa» a d ∧ ¬test «rav-huna-b-r-yehoshua» a d ↔ a ∨ d := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (a d : Prop) :
    test «rav-huna-b-r-yehoshua» False d ∧ ¬test «rav-huna-b-r-yehoshua» a d ↔ a ∧ ¬d := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.OrphanDebtEvidence
