import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 56a:11-13. Jeremiah embeds the receipt. Abaye distinguishes a concession from actual repayment in explaining a separate receipt.
MODEL: Compare explanations for avoiding a second collection of money already paid. Restrict the risk to receipt loss with the underlying deed retained.
-/
namespace Talmud.EmbeddedReceiptRisk
open Catalog

def test (v : Person) (embedded paid lost : Prop) := v=«rabbi-yirmeyah» ∧ embedded ∨ v=«abaye» ∧ (embedded ∨ ¬paid ∨ ¬lost)

theorem criterion (e p l : Prop) :
    test «abaye» e p l ∧ ¬test «rabbi-yirmeyah» e p l ↔ ¬e ∧ (¬p ∨ ¬l) := by
  simp [test,«rabbi-yirmeyah»,«abaye»] at * <;> grind

theorem boundary (p l : Prop) :
    ¬test «abaye» False p l ↔ p ∧ l := by
  simp [test,«rabbi-yirmeyah»,«abaye»] at * <;> grind

end Talmud.EmbeddedReceiptRisk
