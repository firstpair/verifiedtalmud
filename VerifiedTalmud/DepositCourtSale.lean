import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 13a:16. Yosef links the proposed sale to Rabban Shimon ben Gamliel’s court-supervised sale to prevent loss.
MODEL: Test the analogy to the cited rule alone. Do not decide further distinctions about amounts of spoilage.
-/
namespace Talmud.DepositCourtSale
open Catalog

def test (v : Person) (authority : Person) (loss court intervention : Prop) := v=«rav-yosef-b-chiyya» ∧ authority=«rabban-shimon-b-gamliel-(ii)» ∧ (intervention → loss ∧ court)

theorem criterion (l c : Prop) :
    test «rav-yosef-b-chiyya» «rabban-shimon-b-gamliel-(ii)» l c False ∧ ¬test «rav-yosef-b-chiyya» «rabban-shimon-b-gamliel-(ii)» l c True ↔ ¬l ∨ ¬c := by
  simp [test,«rav-yosef-b-chiyya»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (l i : Prop) :
    test «rav-yosef-b-chiyya» «rabban-shimon-b-gamliel-(ii)» l True i ∧ ¬test «rav-yosef-b-chiyya» «rabban-shimon-b-gamliel-(ii)» l False i ↔ l ∧ i := by
  simp [test,«rav-yosef-b-chiyya»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.DepositCourtSale
