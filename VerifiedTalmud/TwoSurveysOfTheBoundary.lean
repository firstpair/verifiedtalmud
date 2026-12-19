import VerifiedTalmud.Catalog
/-! 58b:12–13. Assume eligible measurements within the allowed discrepancy. Whether the two reports come from different locations or different surveyors, the longer bound includes every point certified by either report. Distinguish professional measurement from testimony to the known endpoint. For the two classes named, the Mishnah accepts such recollection under its lenient rule. -/
namespace Talmud.TwoSurveysOfTheBoundary
open Catalog

def paragraph12 : List String := ["מתני׳", "אין", "מודדין", "אלא", "מן", "המומחה", "ריבה", "למקום", "א'", "ומיעט", "למקום", "אחר", "שומעין", "למקום", "שריבה", "ריבה", "לאחד", "ומיעט", "לאחד", "שומעין", "למרובה"]
def paragraph13 : List String := ["ואפילו", "עבד", "אפילו", "שפחה", "נאמנין", "לומר", "עד", "כאן", "תחום", "שבת", "שלא", "אמרו", "חכמים", "את", "הדבר", "להחמיר", "אלא", "להקל:"]

def words : List String := paragraph12 ++ paragraph13
def context59ap1 : List String := ["גמ׳", "למקום", "שריבה", "אין", "למקום", "שמיעט", "לא", "אימא", "אף", "למקום", "שריבה:"]
def context59ap2 : List String := ["ריבה", "לאחד", "ומיעט", "לאחד", "כו':", "הא", "תו", "למה", "לי", "היינו", "הך", "הכי", "קאמר", "ריבה", "אחד", "ומיעט", "אחד", "שומעין", "לזה", "שריבה"]
def reaches (a b point : Nat) := point ≤ max a b
def evidence (expert recallsLimit : Bool) := expert || recallsLimit

theorem textualCase (a b point : Nat) :
    ((words.drop 1).take 5 = ["אין", "מודדין", "אלא", "מן", "המומחה"] ∧
     (words.drop 12).take 3 = ["שומעין", "למקום", "שריבה"] ∧
     (words.drop 15).take 6 = ["ריבה", "לאחד", "ומיעט", "לאחד", "שומעין", "למרובה"]) ∧
    (((context59ap1.drop 7).take 4 = ["אימא", "אף", "למקום", "שריבה:"] ∧ (context59ap2.drop 13).take 7 = ["ריבה", "אחד", "ומיעט", "אחד", "שומעין", "לזה", "שריבה"]) ∧ (reaches a b point ↔ point ≤ a ∨ point ≤ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem consequence (expert : Bool) :
    ((words.drop 21).take 10 = ["ואפילו", "עבד", "אפילו", "שפחה", "נאמנין", "לומר", "עד", "כאן", "תחום", "שבת"] ∧
     (words.drop 37).take 2 = ["אלא", "להקל:"]) ∧
    (evidence expert true ≠ evidence expert false ↔ expert = false) := by
  refine ⟨by decide, ?_⟩
  cases expert <;> decide

end Talmud.TwoSurveysOfTheBoundary
