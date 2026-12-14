import VerifiedTalmud.Catalog
/-! 74a:3–5. The first flag marks Rav Ḥaviva’s view that it acquires outright, the second a place whose custom is that it acquires. The halakha follows the Rabbis that it only binds the curse “He who exacted payment”, except where the custom is to acquire. Rav Ḥaviva says outright acquisition; Rav Pappi reports the marker in Rava’s name. The Rabbis, unnamed, hold only the curse applies. -/
namespace Talmud.MarkerOnMerchandiseAcquires
open Catalog

def paragraph3 : List String := ["אמר", "רב", "פפי", "משמיה", "דרבא", "האי", "סיטומתא", "קניא", "למאי", "הלכתא", "רב", "חביבא", "אמר", "למקניא", "ממש"]
def paragraph4 : List String := ["רבנן", "אמרי", "לקבולי", "עליה", "מי", "שפרע"]
def paragraph5 : List String := ["והלכתא", "לקבולי", "עליה", "מי", "שפרע", "ובאתרא", "דנהיגו", "למקני", "ממש", "קנו:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev fullyAcquires (habibaView localCustom : Bool) := habibaView || localCustom
def viewOf (onlyCurse : Bool) : Person := if onlyCurse then «rav-pappi» else «rav-haviva»

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 0).take 4 = ["אמר", "רב", "פפי", "משמיה"]) else
  if p = «rava» then decide ((words.drop 3).take 3 = ["משמיה", "דרבא", "האי"]) else
  if p = «rav-haviva» then decide ((words.drop 10).take 3 = ["רב", "חביבא", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-haviva» = true ∧
     (words.drop 21).take 10 = ["והלכתא", "לקבולי", "עליה", "מי", "שפרע", "ובאתרא", "דנהיגו", "למקני", "ממש", "קנו:"]) ∧
    (fullyAcquires false true = true ∧ fullyAcquires false false = false ∧ fullyAcquires true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-haviva» = true ∧
     (words.drop 10).take 5 = ["רב", "חביבא", "אמר", "למקניא", "ממש"]) ∧
    (viewOf false = «rav-haviva» ∧ viewOf true = «rav-pappi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarkerOnMerchandiseAcquires
