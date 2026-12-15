import VerifiedTalmud.Catalog
/-! 15b:1–2. Use none for an open question and some true for a stated duty. The two additional statuses are excommunication and the affliction discussed here. Apply the festival prohibition to the mourner through Amos. This paragraph gives no work ruling for the other two statuses and leaves their bed questions open. -/
namespace Talmud.OpenBedQuestionsAndTheWorkAnalogy
open Catalog

def paragraph1 : List String := ["דמות", "דיוקני", "נתתי", "בהן", "ובעונותיהם", "הפכתיה", "כפו", "מטותיהן", "עליה", "מנודה", "ומצורע", "מה", "הן", "בכפיית", "המטה", "תיקו"]
def paragraph2 : List String := ["אבל", "אסור", "בעשיית", "מלאכה", "דכתיב", "(עמוס", "ח,", "י)", "והפכתי", "חגיכם", "לאבל", "מה", "חג", "אסור", "במלאכה", "אף", "אבל", "אסור", "במלאכה"]

def words : List String := paragraph1 ++ paragraph2
inductive Subject where | mourner | excluded | afflicted deriving DecidableEq
open Subject
abbrev beds : Subject → Option Bool | mourner => some true | _ => none
abbrev workBarred (festivalBar : Bool) (s : Subject) := if s = mourner then some festivalBar else none

def inPassage (p : Person) : Bool :=
  if p = «amos» then decide ((words.drop 21).take 1 = ["(עמוס"]) else
  false

theorem textualCase (s : Subject) :
    (inPassage «amos» = true ∧
     (words.drop 6).take 3 = ["כפו", "מטותיהן", "עליה"] ∧
     (words.drop 9).take 7 = ["מנודה", "ומצורע", "מה", "הן", "בכפיית", "המטה", "תיקו"]) ∧
    (beds s = none ↔ s = excluded ∨ s = afflicted) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Subject) :
    (inPassage «amos» = true ∧
     (words.drop 16).take 4 = ["אבל", "אסור", "בעשיית", "מלאכה"] ∧
     (words.drop 21).take 6 = ["(עמוס", "ח,", "י)", "והפכתי", "חגיכם", "לאבל"] ∧
     (words.drop 27).take 8 = ["מה", "חג", "אסור", "במלאכה", "אף", "אבל", "אסור", "במלאכה"]) ∧
    (workBarred true mourner = some true ∧ (beds s = none → workBarred true s = none)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OpenBedQuestionsAndTheWorkAnalogy
