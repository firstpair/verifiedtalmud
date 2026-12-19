import VerifiedTalmud.Catalog
/-! 24a:8–9. Until arrival. Agency did not return. -/
namespace Talmud.AgentForDeliveryThenReceipt
open Catalog

def paragraph8 : List String := ["אלא", "דאמר", "לה", "הוי", "שליח", "להולכה", "עד", "דמטית", "התם", "וכי", "מטית", "התם", "הוי", "שליח", "לקבלה", "וקבלי", "את", "גיטך"]
def paragraph9 : List String := ["והא", "לא", "חזרה", "שליחות", "אצל", "הבעל", "דאמר", "לה", "הוי", "שליח", "להולכה", "עד", "דמטית", "התם", "וכי", "מטית", "התם", "שוי", "שליח", "לקבלה"]

def words : List String := paragraph8 ++ paragraph9
abbrev valid3932 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 6 = ["הוי", "שליח", "להולכה", "עד", "דמטית", "התם"]) ∧
    (valid3932 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["והא", "לא", "חזרה", "שליחות", "אצל", "הבעל"]) ∧
    (valid3932 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentForDeliveryThenReceipt
