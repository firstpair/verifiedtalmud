import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 5a:2-3. Zeiri’s direct warning and Rav Nahman bar Yitzhak’s inference through forgetting give distinct routes.
MODEL: Test support from the negative imperative and from the link to forgetting together with the warning against it. The variables indicate which textual premises are granted.
-/
namespace Talmud.ArroganceWarningGrounds
open Catalog

def test (v : Person) (d l f : Prop) := v=«zeiri» ∧ d ∨ v=«rav-nahman-b-yitzhak» ∧ l ∧ f

theorem criterion (d l f : Prop) :
    test «zeiri» d l f ∧ ¬test «rav-nahman-b-yitzhak» d l f ↔ d ∧ (¬l ∨ ¬f) := by
  simp [test,«zeiri»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (d f : Prop) :
    ¬test «zeiri» d True f ∧ test «rav-nahman-b-yitzhak» d True f ∧ ¬test «rav-nahman-b-yitzhak» d False f ↔ ¬d ∧ f := by
  simp [test,«zeiri»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.ArroganceWarningGrounds
