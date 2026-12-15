import VerifiedTalmud.Catalog
/-! 92a:2. The taste of wine precedes the inquiry and the explanation about the vines. Record Shmuel’s reasoning in narrative order without generalizing it into a claim about agriculture. -/
namespace Talmud.ShmuelAndTheTasteOfWineInDates
open Catalog

def words : List String := ["שמואל", "אייתי", "ליה", "אריסיה", "תמרי", "אכיל", "טעים", "בהו", "טעמא", "דחמרא", "א\"ל", "מאי", "האי", "א\"ל", "ביני", "גופני", "קיימי", "אמר", "מכחשי", "בחמרא", "כולי", "האי", "למחר", "אייתי", "לי", "מקורייהו:"]

abbrev speaker := «shmuel-(amora)»
inductive Step where | taste | inquiry | location | inference | request deriving DecidableEq
abbrev story := [Step.taste,.inquiry,.location,.inference,.request]

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["שמואל", "אייתי", "ליה", "אריסיה", "תמרי"] ∧
     (words.drop 6).take 4 = ["טעים", "בהו", "טעמא", "דחמרא"] ∧
     (words.drop 11).take 2 = ["מאי", "האי"] ∧
     (words.drop 14).take 3 = ["ביני", "גופני", "קיימי"]) ∧
    (speaker = «shmuel-(amora)» ∧ story.take 3 = [.taste,.inquiry,.location]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 3 = ["ביני", "גופני", "קיימי"] ∧
     (words.drop 18).take 4 = ["מכחשי", "בחמרא", "כולי", "האי"] ∧
     (words.drop 22).take 4 = ["למחר", "אייתי", "לי", "מקורייהו:"]) ∧
    (story.idxOf .location < story.idxOf .inference ∧ story.idxOf .inference < story.idxOf .request) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelAndTheTasteOfWineInDates
