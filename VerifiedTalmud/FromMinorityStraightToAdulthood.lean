import VerifiedTalmud.Catalog
/-! 80a:11–12. The flags mark the stage of a young woman and of an adult. For Rabbi Meir the fine belongs to the young-woman stage, so the objection assumes she has one. She passes from minority directly to adulthood, so the first flag is never true for her. -/
namespace Talmud.FromMinorityStraightToAdulthood
open Catalog

def paragraph11 : List String := ["מתקיף", "לה", "רב", "יוסף", "לרב", "אילונית", "לרבי", "מאיר", "יהא", "לה", "קנס"]
def paragraph12 : List String := ["אמר", "ליה", "אביי", "מקטנותה", "יצתה", "לבגר"]

def words : List String := paragraph11 ++ paragraph12
abbrev fine (youngWoman adult : Bool) := youngWoman && !adult

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "יוסף"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["יוסף", "לרב", "אילונית"]) else
  if p = «rabbi-meir» then decide ((words.drop 6).take 2 = ["לרבי", "מאיר"]) else
  if p = «abaye» then decide ((words.drop 13).take 2 = ["אביי", "מקטנותה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 6 = ["אילונית", "לרבי", "מאיר", "יהא", "לה", "קנס"]) ∧
    (fine true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 3 = ["מקטנותה", "יצתה", "לבגר"]) ∧
    (fine false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FromMinorityStraightToAdulthood
