import VerifiedTalmud.Catalog
/-! 3a:10. Mar Zutra: as fit or unfit. The flag says whether the dispute concerns the structure. As fulfilled or not. -/
namespace Talmud.TwoDisputesInTheSukka
open Catalog

def words : List String := ["אמר", "מר", "זוטרא", "מתניתין", "נמי", "דיקא", "מדקתני", "ב\"ש", "פוסלין", "וב\"ה", "מכשירין", "ואם", "איתא", "בש\"א", "לא", "יצא", "וב\"ה", "אומרים", "יצא", "מיבעי", "ליה"]

abbrev phrasing2287 (aboutStructure : Bool) : String := if aboutStructure then "unfit" else "not fulfilled"

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 3 = ["אמר", "מר", "זוטרא"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     (words.drop 7).take 4 = ["ב\"ש", "פוסלין", "וב\"ה", "מכשירין"]) ∧
    (phrasing2287 true = "unfit") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-zutra» = true ∧
     (words.drop 13).take 8 = ["בש\"א", "לא", "יצא", "וב\"ה", "אומרים", "יצא", "מיבעי", "ליה"]) ∧
    (phrasing2287 false = "not fulfilled") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDisputesInTheSukka
