import VerifiedTalmud.Catalog
/-! 61b:3–4. The flags mark approving of the inciter and listening to him; the verse forbids both. Each verse brings one case out of the other, so the law covers whichever is present. -/
namespace Talmud.ApprovingTheInciterIndividual
open Catalog

def paragraph3 : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דכתיב", "(דברים", "יג,", "ט)", "לא", "תאבה", "לו", "ולא", "תשמע", "אליו", "הא", "אבה", "ושמע", "חייב"]
def paragraph4 : List String := ["איתיביה", "אביי", "מי", "שאני", "בין", "ניסת", "דרבים", "לניסת", "יחיד", "והתניא", "(דברים", "יג,", "ז)", "כי", "יסיתך", "אחיך", "בן", "אמך", "אחד", "יחיד", "הניסת", "ואחר", "רבים", "הניסתים", "והוציא", "הכתוב", "יחיד", "מכלל", "רבים", "ורבים", "מכלל", "יחיד"]

def words : List String := paragraph3 ++ paragraph4
abbrev liableForAssent (approved listened : Bool) := approved && listened
abbrev covered (individual multitude : Bool) := individual || multitude

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 20).take 2 = ["איתיביה", "אביי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["הא", "אבה", "ושמע", "חייב"]) ∧
    (liableForAssent true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (i m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 44).take 8 = ["והוציא", "הכתוב", "יחיד", "מכלל", "רבים", "ורבים", "מכלל", "יחיד"]) ∧
    (covered i true = true ∧ covered true m = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases m <;> decide

end Talmud.ApprovingTheInciterIndividual
