import VerifiedTalmud.Catalog
/-! 26b:12–13. Both retain the house when only courtyard rights were expressly renounced. One reading allows an express extension. The other bars complete withdrawal. The question is left open here. -/
namespace Talmud.ExpressRenunciationOfTheHouse
open Catalog

def paragraph12 : List String := ["ולרבנן", "אי", "אמר", "מבטילנא", "מאי", "טעמא", "דרבנן", "משום", "דקסברי", "המבטל", "רשות", "חצירו", "רשות", "ביתו", "לא", "ביטל", "והאי", "אמר", "מבטילנא"]
def paragraph13 : List String := ["או", "דלמא", "טעמא", "דרבנן", "משום", "דלא", "עביד", "איניש", "דמסלק", "נפשיה", "לגמרי", "מבית", "וחצר", "והוי", "כי", "אורח", "לגבייהו", "והאי", "כי", "אמר", "מבטילנא", "לאו", "כל", "כמיניה", "(קאמר)"]

def words : List String := paragraph12 ++ paragraph13
abbrev released (speechEffective explicitHouse : Bool) := speechEffective && explicitHouse

theorem textualCase  :
    ((words.drop 9).take 7 = ["המבטל", "רשות", "חצירו", "רשות", "ביתו", "לא", "ביטל"] ∧
     (words.drop 16).take 3 = ["והאי", "אמר", "מבטילנא"]) ∧
    (released true false = false ∧ released false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 19).take 2 = ["או", "דלמא"] ∧
     (words.drop 27).take 5 = ["דמסלק", "נפשיה", "לגמרי", "מבית", "וחצר"] ∧
     (words.drop 40).take 4 = ["לאו", "כל", "כמיניה", "(קאמר)"]) ∧
    (released true h ≠ released false h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ExpressRenunciationOfTheHouse
