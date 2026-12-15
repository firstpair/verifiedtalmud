import VerifiedTalmud.Catalog
/-! 27a:5–7. His comparison with home supplies one daytime and one nighttime meal per day. The edition applies the count to seven days. If the comparison imports freedom to eat, it supplies no duty even on the first night. The model isolates this inference before any separate source for the first night. -/
namespace Talmud.TwoMealsOrChoiceInTheSukka
open Catalog

def paragraph5 : List String := ["גמ׳", "מ\"ט", "דר'", "אליעזר", "תשבו", "כעין", "תדורו", "מה", "דירה", "אחת", "ביום", "ואחת", "בלילה", "אף", "סוכה", "אחת", "ביום", "ואחת", "בלילה"]
def paragraph6 : List String := ["ורבנן", "כדירה", "מה", "דירה", "אי", "בעי", "אכיל", "אי", "בעי", "לא", "אכיל", "אף", "סוכה", "נמי", "אי", "בעי", "אכיל", "אי", "בעי", "לא", "אכיל"]
def paragraph7 : List String := ["אי", "הכי", "אפי'", "לילי", "יום", "טוב", "ראשון", "נמי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev scheduled (days : Nat) := days + days
abbrev inferredDuty (fixedSchedule : Bool) (_firstNight : Bool) := fixedSchedule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["דר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 3 = ["תשבו", "כעין", "תדורו"] ∧
     (words.drop 13).take 6 = ["אף", "סוכה", "אחת", "ביום", "ואחת", "בלילה"]) ∧
    (scheduled 7 = 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (night : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 23).take 7 = ["אי", "בעי", "אכיל", "אי", "בעי", "לא", "אכיל"] ∧
     (words.drop 42).take 6 = ["אפי'", "לילי", "יום", "טוב", "ראשון", "נמי"]) ∧
    (inferredDuty false night = false ∧ inferredDuty false true = false) := by
  refine ⟨by decide, ?_⟩
  cases night <;> decide

end Talmud.TwoMealsOrChoiceInTheSukka
