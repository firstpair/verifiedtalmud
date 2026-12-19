import VerifiedTalmud.Catalog
/-! 84b:5–7. Asked. Not omitted. -/
namespace Talmud.CrushedTesticlesOmitted
open Catalog

def paragraph5 : List String := ["ואי", "איפוך", "ונסוב", "מותרות", "ליבמיהן", "ואסורות", "לבעליהן", "מותרות", "לאלו", "ולאלו", "גיורות", "אסורות", "לאלו", "ולאלו", "אילוניות"]
def paragraph6 : List String := ["תנא", "ושייר", "מאי", "שייר", "דהאי", "שייר", "שייר", "פצוע", "דכא"]
def paragraph7 : List String := ["אי", "משום", "פצוע", "דכא", "לאו", "שיורא", "דהא", "תנא", "ליה", "חייבי", "לאוין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev omitted5034 : Bool := false

theorem textualCase  :
    ((words.drop 15).take 4 = ["תנא", "ושייר", "מאי", "שייר"]) ∧
    (omitted5034 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 7 = ["לאו", "שיורא", "דהא", "תנא", "ליה", "חייבי", "לאוין"]) ∧
    (omitted5034 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrushedTesticlesOmitted
