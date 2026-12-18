import VerifiedTalmud.Catalog
/-! 98a:6–7. Distance rolled. Forbidden. -/
namespace Talmud.ScrollWithinFourCubits
open Catalog

def paragraph6 : List String := ["תוך", "ד'", "אמות", "דאי", "נפיל", "ומייתי", "ליה", "לא", "אתי", "לידי", "חיוב", "חטאת", "שרו", "ליה", "רבנן"]
def paragraph7 : List String := ["חוץ", "לארבע", "אמות", "דאי", "מייתי", "ליה", "אתי", "לידי", "חיוב", "חטאת", "לא", "שרו", "ליה", "רבנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayRoll3246 (cubits : Nat) : Bool := cubits < 4

theorem textualCase  :
    ((words.drop 0).take 15 = ["תוך", "ד'", "אמות", "דאי", "נפיל", "ומייתי", "ליה", "לא", "אתי", "לידי", "חיוב", "חטאת", "שרו", "ליה", "רבנן"]) ∧
    (mayRoll3246 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 14 = ["חוץ", "לארבע", "אמות", "דאי", "מייתי", "ליה", "אתי", "לידי", "חיוב", "חטאת", "לא", "שרו", "ליה", "רבנן"]) ∧
    (mayRoll3246 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrollWithinFourCubits
