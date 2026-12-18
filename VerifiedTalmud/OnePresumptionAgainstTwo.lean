import VerifiedTalmud.Catalog
/-! 76a:1. Count of opposing presumptions. No one accepts blemishes. -/
namespace Talmud.OnePresumptionAgainstTwo
open Catalog

def words : List String := ["חדא", "במקום", "תרתי", "וחדא", "במקום", "תרתי", "לא", "אמרינן", "עד", "שלא", "תתארס", "העמד", "הגוף", "על", "חזקתו", "לא", "איכא", "למימר", "מאי", "איכא", "חזקה", "דאין", "אדם", "שותה", "בכוס", "אלא", "אם", "כן", "בודקו", "והאי", "ראה", "וניפייס", "הוא", "אדרבה", "חזקה", "אין", "אדם", "מיפייס", "במומין", "והעמד", "ממון", "על", "חזקתו"]

abbrev decisive3351 (against : Nat) : Bool := against < 2

theorem textualCase  :
    ((words.drop 0).take 3 = ["חדא", "במקום", "תרתי"]) ∧
    (decisive3351 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 6 = ["אדרבה", "חזקה", "אין", "אדם", "מיפייס", "במומין"]) ∧
    (decisive3351 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnePresumptionAgainstTwo
