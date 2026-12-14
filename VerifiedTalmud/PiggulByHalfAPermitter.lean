import VerifiedTalmud.Catalog
/-! 110a:23–25. 1 is Rabbi Meir, 2 the Rabbis and 3 Rabbi Eliezer. The same numbering. -/
namespace Talmud.PiggulByHalfAPermitter
open Catalog

def paragraph23 : List String := ["אליבא", "דמאן", "אי", "אליבא", "דרבי", "מאיר", "דאמר", "מפגלין", "בחצי", "מתיר", "מישרא", "שרי"]
def paragraph24 : List String := ["אי", "אליבא", "דרבנן", "דאמרי", "אין", "מפגלין", "בחצי", "מתיר", "לא", "מישרא", "שרי", "ולא", "מקלש", "קליש"]
def paragraph25 : List String := ["אלא", "אליבא", "דרבי", "אליעזר", "ר\"א", "כרבנן", "סבירא", "ליה", "דאמר", "אין", "מפגלין", "בחצי", "מתיר"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev view (who : Nat) : Bool := who == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["מאיר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 28).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 3 = ["מפגלין", "בחצי", "מתיר"]) ∧
    (view 1 = true ∧ view 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 26).take 4 = ["אלא", "אליבא", "דרבי", "אליעזר"]) ∧
    (view 3 = view 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulByHalfAPermitter
