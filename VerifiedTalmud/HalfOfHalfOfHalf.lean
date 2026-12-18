import VerifiedTalmud.Catalog
/-! 83a:1. Half of half of half of the base measure. The measures do not correspond exactly. -/
namespace Talmud.HalfOfHalfOfHalf
open Catalog

def words : List String := ["תנא", "וחצי", "חצי", "חציה", "לטמא", "טומאת", "אוכלין", "ותנא", "דידן", "מ\"ט", "לא", "תני", "טומאת", "אוכלין", "משום", "דלא", "שוו", "שיעורייהו", "להדדי"]

abbrev foodMeasure2669 (base : Nat) : Nat := base / 8

theorem textualCase  :
    ((words.drop 0).take 7 = ["תנא", "וחצי", "חצי", "חציה", "לטמא", "טומאת", "אוכלין"]) ∧
    (foodMeasure2669 16 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["משום", "דלא", "שוו", "שיעורייהו", "להדדי"]) ∧
    (foodMeasure2669 16 * 8 = 16) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfOfHalfOfHalf
