import VerifiedTalmud.Catalog
/-! 76b:1. All but two. Shewbread and the High Priest’s griddle cake. -/
namespace Talmud.LoavesIncreasedOrDecreased
open Catalog

def words : List String := ["דאמר", "כי", "האי", "תנא", "דתניא", "כל", "המנחות", "שריבה", "במדת", "חלתן", "או", "שמיעט", "במדת", "חלתן", "כשרות", "חוץ", "מלחם", "הפנים", "וחביתי", "כהן", "גדול", "ויש", "אומרים", "אף", "לחמי", "תודה", "ונזירות"]

abbrev fit2923 (offering : String) : Bool := offering != "shewbread" && offering != "griddle cake"

theorem textualCase  :
    ((words.drop 5).take 10 = ["כל", "המנחות", "שריבה", "במדת", "חלתן", "או", "שמיעט", "במדת", "חלתן", "כשרות"]) ∧
    (fit2923 "thanks" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["חוץ", "מלחם", "הפנים", "וחביתי", "כהן", "גדול"]) ∧
    (fit2923 "shewbread" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoavesIncreasedOrDecreased
