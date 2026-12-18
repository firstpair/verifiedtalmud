import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 124b:16–17. The first flag says the question requires reasoning, the second that the one asked was exhausted. He diverted Rav Avya with “a raven flies”; a man who is not exhausted does not evade a question. Rabba bar Rav Huna explained to his son that he was “sustained with raisin cakes”, exhausted, and Rav Avya asked something that required reasoning. -/
namespace Talmud.TheRavenFliesAndTheQuestionThatNeedsReason
open Catalog

def paragraph16 : List String := ["אמר", "ליה", "עורבא", "פרח"]
def paragraph17 : List String := ["א\"ל", "רבא", "בריה", "ולאו", "היינו", "רב", "אויא", "סבא", "מפומבדיתא", "דמשבח", "לן", "מר", "בגויה", "דגברא", "רבה", "הוא", "א\"ל", "אני", "היום", "(שיר", "השירים", "ב,", "ה)", "סמכוני", "באשישות", "ובעא", "מינאי", "מילתא", "דבעי", "טעמא"]

def words : List String := paragraph16 ++ paragraph17
abbrev evaded (needsReasoning tired : Bool) : Bool := needsReasoning && tired

def inPassage (p : Person) : Bool :=
  if p = «rav-aviya-the-elder» then decide ((words.drop 9).take 4 = ["רב", "אויא", "סבא", "מפומבדיתא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rava-b-rabbah-b-rav-huna» then decide ((paragraph17.drop 1).take 2 = ["רבא", "בריה"]) else
  if p = «rabbah-b-rav-huna» then decide ((paragraph17.drop 9).take 4 = ["דמשבח", "לן", "מר", "בגויה"]) else
  false

theorem textualCase (q : Bool) :
    (participant «rava-b-rabbah-b-rav-huna» = true ∧
     participant «rabbah-b-rav-huna» = true) ∧
    ((inPassage «rav-aviya-the-elder» = true ∧
     (words.drop 0).take 4 = ["אמר", "ליה", "עורבא", "פרח"]) ∧
    (evaded q false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence  :
    (participant «rava-b-rabbah-b-rav-huna» = true ∧
     participant «rabbah-b-rav-huna» = true) ∧
    ((inPassage «rav-aviya-the-elder» = true ∧
     (words.drop 29).take 5 = ["ובעא", "מינאי", "מילתא", "דבעי", "טעמא"]) ∧
    (evaded true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRavenFliesAndTheQuestionThatNeedsReason
