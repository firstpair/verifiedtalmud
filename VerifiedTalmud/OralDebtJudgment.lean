import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 175b:13-16. Rav denies collection of oral debt from heirs. Rabbi Yoḥanan allows it. Rav replies that the apparent counterexample went to court.
MODEL: Use the initial judicial explanation and treat a prior judgment as documented, without deciding later refinements.
-/
namespace Talmud.OralDebtJudgment
open Catalog

def test (v : Person) (judged heirs : Prop) := heirs ∧ (v=«rabbi-yochanan-b-napacha» ∨ judged)

theorem diagnostic (j h : Prop) :
    (test «rabbi-yochanan-b-napacha» j h ∧ ¬test «rav» j h) ↔ h ∧ ¬j := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem transformation (j h : Prop) :
    (test «rav» True h ∧ ¬test «rav» j h) ↔ test «rabbi-yochanan-b-napacha» j h ∧ ¬test «rav» j h := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.OralDebtJudgment
