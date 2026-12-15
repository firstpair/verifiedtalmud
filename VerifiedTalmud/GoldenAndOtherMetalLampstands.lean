import VerifiedTalmud.Catalog
/-! 28a:14–16. List the talent weight, ornamental details and the beaten-work requirement in the order addressed by the discussion. Keep all unrelated requirements satisfied. A branchless stand falls outside the category in either metal. -/
namespace Talmud.GoldenAndOtherMetalLampstands
open Catalog

def paragraph14 : List String := ["מאי", "דרשא", "דתניא", "(שמות", "כה,", "לט)", "ככר", "זהב", "טהור", "יעשה", "אותה", "את", "כל", "הכלים", "האלה", "באה", "זהב", "באה", "ככר", "אינה", "באה", "זהב", "אינה", "באה", "ככר", "(שמות", "כה,", "לא)", "גביעיה", "כפתוריה", "ופרחיה", "באה", "זהב", "באה", "גביעים", "כפתורים", "ופרחים", "אינה", "באה", "זהב", "אינה", "באה", "גביעים", "כפתורים", "ופרחים"]
def paragraph15 : List String := ["ואימא", "נמי", "באה", "זהב", "באה", "קנים", "אינה", "באה", "זהב", "אינה", "באה", "קנים", "ההוא", "פמוט", "מיקרי"]
def paragraph16 : List String := ["(במדבר", "ח,", "ד)", "וזה", "מעשה", "המנורה", "מקשה", "זהב", "באה", "זהב", "באה", "מקשה", "אינה", "באה", "זהב", "אינה", "באה", "מקשה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev specifications (gold : Bool) := (gold,gold,gold)
abbrev lampstand (branches : Bool) (gold fullDetails : Bool) := branches && (!gold || fullDetails)

theorem textualCase  :
    ((words.drop 15).take 10 = ["באה", "זהב", "באה", "ככר", "אינה", "באה", "זהב", "אינה", "באה", "ככר"] ∧
     (words.drop 28).take 3 = ["גביעיה", "כפתוריה", "ופרחיה"]) ∧
    (specifications true = (true,true,true) ∧ specifications false = (false,false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 51).take 9 = ["אינה", "באה", "זהב", "אינה", "באה", "קנים", "ההוא", "פמוט", "מיקרי"] ∧
     (words.drop 68).take 10 = ["באה", "זהב", "באה", "מקשה", "אינה", "באה", "זהב", "אינה", "באה", "מקשה"]) ∧
    (lampstand false g true = false ∧ (lampstand true g false = true ↔ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GoldenAndOtherMetalLampstands
