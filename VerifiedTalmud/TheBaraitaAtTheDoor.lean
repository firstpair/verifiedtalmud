import VerifiedTalmud.Catalog
/-! 22a:14. The introductory words open the teaching continued on 22b. Its first objection requires both elements in the text. A door alone cannot meet even that requirement, regardless of the additional conditions. The teaching also distinguishes one occasion from separate acts and a standing door from a detached one. With the two objects fixed neither further condition alone suffices. This formalizes the textual alternatives. -/
namespace Talmud.TheBaraitaAtTheDoor
open Catalog

def words : List String := ["ת\"ר"]
def context22bp1 : List String := ["אילו", "נאמר", "אזנו", "בדלת", "הייתי", "אומר", "ידקור", "כנגד", "אזנו", "בדלת", "דלת", "אין", "אזנו", "לא", "ואזן", "לא", "והכתיב", "(שמות", "כא,", "ו)", "ורצע", "אדוניו", "את", "אזנו", "במרצע"]
def context22bp2 : List String := ["אלא", "הייתי", "אומר", "ירצענה", "לאזן", "מאבראי", "ויניחנה", "על", "הדלת", "וידקור", "כנגד", "אזנו", "בדלת", "תלמוד", "לומר", "באזנו", "ובדלת", "הא", "כיצד", "דוקר", "והולך", "עד", "שמגיע", "אצל", "דלת"]
def context22bp3 : List String := ["דלת", "שומע", "אני", "בין", "עקורה", "בין", "שאינה", "עקורה", "ת\"ל", "מזוזה", "מה", "מזוזה", "מעומד", "אף", "דלת", "נמי", "מעומד"]


def reading (ear door sameOccasion upright : Bool) := ear && door && sameOccasion && upright

theorem opening (s u : Bool) :
    ((context22bp1.drop 10).take 4 = ["דלת", "אין", "אזנו", "לא"] ∧
     (context22bp1.drop 20).take 5 = ["ורצע", "אדוניו", "את", "אזנו", "במרצע"] ∧
     (words.drop 0).take 1 = ["ת\"ר"]) ∧
    (reading false true s u = false ∧ reading true false s u = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases u <;> decide

theorem furtherConditions (s u : Bool) :
    ((context22bp1.drop 20).take 5 = ["ורצע", "אדוניו", "את", "אזנו", "במרצע"] ∧
     (context22bp2.drop 3).take 3 = ["ירצענה", "לאזן", "מאבראי"] ∧
     (context22bp2.drop 13).take 4 = ["תלמוד", "לומר", "באזנו", "ובדלת"] ∧
     (context22bp3.drop 10).take 7 = ["מה", "מזוזה", "מעומד", "אף", "דלת", "נמי", "מעומד"] ∧
     (words.drop 0).take 1 = ["ת\"ר"]) ∧
    (reading true true s u = true ↔ s = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases u <;> decide

end Talmud.TheBaraitaAtTheDoor
