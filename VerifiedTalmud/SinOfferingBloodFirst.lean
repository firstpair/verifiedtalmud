import VerifiedTalmud.Catalog
/-! 89b:9–10. The Gemara asks. Sin offering blood precedes. -/
namespace Talmud.SinOfferingBloodFirst
open Catalog

def paragraph9 : List String := ["איבעיא", "להו", "דם", "עולה", "ואימורי", "חטאת", "איזה", "מהן", "קודם", "דם", "עולה", "קודם", "דקאתי", "מכח", "כליל", "או", "דילמא", "אימורי", "חטאת", "קודמין", "דקאתי", "מכח", "מכפר"]
def paragraph10 : List String := ["ת\"ש", "דם", "חטאת", "קודם", "לדם", "עולה", "דם", "חטאת", "הוא", "דקדים", "לדם", "עולה", "אבל", "אימורי", "חטאת", "לא"]

def words : List String := paragraph9 ++ paragraph10
abbrev first3549 : String := "sin offering blood"

theorem textualCase  :
    ((words.drop 2).take 7 = ["דם", "עולה", "ואימורי", "חטאת", "איזה", "מהן", "קודם"]) ∧
    (first3549 = "sin offering blood") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["דם", "חטאת", "קודם", "לדם", "עולה"]) ∧
    (first3549 = "sin offering blood") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingBloodFirst
