import VerifiedTalmud.Catalog
/-! 20b:11. The mats are of wood; they are idan, unfit as a wick, only if they have pulp between the layers, which the second flag marks. He peeled it and showed him the pulp in between; with the pulp present, the result follows the first flag, that it is wood. -/
namespace Talmud.IdanWickAmongTheMats
open Catalog

def words : List String := ["ולא", "בפתילת", "האידן:", "אחוינא:", "רבין", "ואביי", "הוו", "קאזלו", "בפקתא", "דטמרוריתא", "חזינהו", "להנהו", "ארבתא", "אמר", "ליה", "רבין", "לאביי", "היינו", "אידן", "דתנן", "אמר", "ליה", "ההיא", "עץ", "בעלמא", "הוא", "קלף", "ואחוי", "ליה", "עמרניתא", "דביני", "ביני:", "ולא", "בפתילת", "המדבר:", "שברא:"]

abbrev isIdan (woodMat pulpBetween : Bool) := woodMat && pulpBetween

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 15).take 2 = ["רבין", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 5).take 2 = ["ואביי", "הוו"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 3 = ["היינו", "אידן", "דתנן"]) ∧
    (isIdan true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 26).take 5 = ["קלף", "ואחוי", "ליה", "עמרניתא", "דביני"]) ∧
    (isIdan w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.IdanWickAmongTheMats
