import VerifiedTalmud.Catalog
/-! 28b:6–7. Compare the tentative metal and value criteria. The next teaching challenges this reconstruction. Assume wood is not metal. The calculation does not identify the tentative test with Rabbi Yose’s actual interpretive method. -/
namespace Talmud.ServiceVesselInterpretations
open Catalog

def paragraph6 : List String := ["מיהו", "מר", "סבר", "מה", "הפרט", "מפורש", "של", "מתכת", "אף", "כל", "של", "מתכת", "ומר", "סבר", "מה", "הפרט", "מפורש", "דבר", "חשוב", "אף", "כל", "דבר", "חשוב", "אמר", "ליה", "סמי", "דידך", "מקמי", "דידי"]
def paragraph7 : List String := ["דתניא", "כלי", "שרת", "שעשאן", "של", "עץ", "רבי", "פוסל", "ורבי", "יוסי", "ברבי", "יהודה", "מכשיר", "במאי", "קא", "מיפלגי", "רבי", "דריש", "כללי", "ופרטי", "ורבי", "יוסי", "בר'", "יהודה", "דריש", "ריבויי", "ומיעוטי"]

def words : List String := paragraph6 ++ paragraph7
abbrev material (metal valuable byMetal : Bool) := if byMetal then metal else valuable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 38).take 1 = ["יוסי"]) else
  false

theorem textualCase (m v : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 3).take 5 = ["מה", "הפרט", "מפורש", "של", "מתכת"] ∧
     (words.drop 14).take 5 = ["מה", "הפרט", "מפורש", "דבר", "חשוב"]) ∧
    (material m v true ≠ material m v false ↔ m ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 30).take 5 = ["כלי", "שרת", "שעשאן", "של", "עץ"] ∧
     (words.drop 37).take 5 = ["ורבי", "יוסי", "ברבי", "יהודה", "מכשיר"]) ∧
    ((material false v false = true ∧ material false v true = false) ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ServiceVesselInterpretations
