import VerifiedTalmud.Catalog
/-! 66b:12. Represent the woman’s premise without asserting that all participants actually acted alike. Record the closing verb as textual evidence without endorsing the generalization in the reply. -/
namespace Talmud.GoldenCalfQuestionAndSpinningCitation
open Catalog

def words : List String := ["שאלה", "אשה", "חכמה", "את", "ר'", "אליעזר", "מאחר", "שמעשה", "העגל", "שוין", "מפני", "מה", "אין", "מיתתן", "שוה", "אמר", "לה", "אין", "חכמה", "לאשה", "אלא", "בפלך", "וכן", "הוא", "אומר", "(שמות", "לה,", "כה)", "וכל", "אשה", "חכמת", "לב", "בידיה", "טוו"]

abbrev puzzle (sameAct sameDeath : Bool) := sameAct && !sameDeath
abbrev respondent := «rabbi-eliezer-b-hyrcanus»
abbrev closing := words.reverse.take 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 9 = ["מאחר", "שמעשה", "העגל", "שוין", "מפני", "מה", "אין", "מיתתן", "שוה"]) ∧
    (puzzle true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["שאלה", "אשה", "חכמה", "את", "ר'", "אליעזר"] ∧
     (words.drop 28).take 6 = ["וכל", "אשה", "חכמת", "לב", "בידיה", "טוו"]) ∧
    (respondent = «rabbi-eliezer-b-hyrcanus» ∧ closing = ["טוו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoldenCalfQuestionAndSpinningCitation
