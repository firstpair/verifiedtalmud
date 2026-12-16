import VerifiedTalmud.Catalog
/-! 18b:1. The guard questions the assurance. Meir offers a demonstration before calling for an answer. The dogs withdraw and the guard then releases the woman to Meir. This records narrative order. -/
namespace Talmud.TheGuardsQuestionAndMeirsAnswer
open Catalog

def words : List String := ["ומי", "יימר", "דהכי", "איכא", "[א\"ל", "השתא", "חזית]", "הוו", "הנהו", "כלבי", "דהוו", "קא", "אכלי", "אינשי", "שקל", "קלא", "שדא", "בהו", "הוו", "קאתו", "למיכליה", "אמר", "אלהא", "דמאיר", "ענני", "שבקוה", "ויהבה", "ליה"]

abbrev events519 := ["challenge","demonstration","invocation","withdrawal","release"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 1 = ["דמאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["ומי", "יימר", "דהכי", "איכא"] ∧
     (words.drop 4).take 3 = ["[א\"ל", "השתא", "חזית]"] ∧
     (words.drop 21).take 4 = ["אמר", "אלהא", "דמאיר", "ענני"]) ∧
    (events519.take 3 = ["challenge","demonstration","invocation"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 3 = ["שבקוה", "ויהבה", "ליה"]) ∧
    (events519.drop 3 = ["withdrawal","release"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGuardsQuestionAndMeirsAnswer
