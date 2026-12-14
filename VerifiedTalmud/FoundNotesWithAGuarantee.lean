import VerifiedTalmud.Catalog
/-! 12b:16–17. The first flag records a property guarantee in the note, the second selects the view of the Rabbis. In their view the court would collect from purchasers in either case, so no note is returned. -/
namespace Talmud.FoundNotesWithAGuarantee
open Catalog

def paragraph16 : List String := ["מתני׳", "מצא", "שטרי", "חוב", "אם", "יש", "בהן", "אחריות", "נכסים", "לא", "יחזיר", "שבית", "דין", "נפרעין", "מהן", "אין", "בהן", "אחריות", "נכסים", "יחזיר", "שאין", "בית", "דין", "נפרעין", "מהן", "דברי", "רבי", "מאיר"]
def paragraph17 : List String := ["וחכמים", "אומרים", "בין", "כך", "ובין", "כך", "לא", "יחזיר", "מפני", "שבית", "דין", "נפרעין", "מהן:"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayReturn (guarantee rabbisView : Bool) := !guarantee && !rabbisView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 25).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 5 = ["אין", "בהן", "אחריות", "נכסים", "יחזיר"]) ∧
    (mayReturn g false = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 6 = ["בין", "כך", "ובין", "כך", "לא", "יחזיר"]) ∧
    (mayReturn g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FoundNotesWithAGuarantee
