import VerifiedTalmud.Catalog
/-! 19b:15. For this receipt true as a recipient denotes the husband. Her acknowledgment of payment determines the return in the stated rule. None means withholding it from both parties. The rule never directs the finder to hand it to the wife. -/
namespace Talmud.TheFoundReceiptAndTheWifesAcknowledgment
open Catalog

def words : List String := ["ת\"ר", "מצא", "שובר", "בזמן", "שהאשה", "מודה", "יחזיר", "לבעל", "אין", "האשה", "מודה", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה"]

abbrev return127 (admits : Bool) : Option Bool := if admits then some true else none

theorem textualCase (a : Bool) :
    ((words.drop 1).take 7 = ["מצא", "שובר", "בזמן", "שהאשה", "מודה", "יחזיר", "לבעל"]) ∧
    (return127 a = some true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 8).take 9 = ["אין", "האשה", "מודה", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה"]) ∧
    ((return127 a = none ↔ a = false) ∧ return127 a ≠ some false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheFoundReceiptAndTheWifesAcknowledgment
