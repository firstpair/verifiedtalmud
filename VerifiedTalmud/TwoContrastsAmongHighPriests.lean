import VerifiedTalmud.Catalog
/-! 11b:4–6. Hold current office fixed and compare oil with investiture by garments. The error bull concerns the transgression described by the Mishnah. Fix the method of consecration. The other service coordinate represents shared eligibility for the remaining Day of Atonement service. -/
namespace Talmud.TwoContrastsAmongHighPriests
open Catalog

def paragraph4 : List String := ["מתני׳", "ואיזהו", "המשיח", "המשוח", "בשמן", "המשחה", "לא", "המרובה", "בבגדים", "אין", "בין", "כהן", "המשוח", "בשמן", "המשחה", "למרובה", "בגדים", "אלא", "פר", "הבא", "על", "כל", "המצות"]
def paragraph5 : List String := ["ואין", "בין", "כהן", "משמש", "לכהן", "שעבר", "אלא", "פר", "יוה\"כ", "ועשירית", "האיפה"]
def paragraph6 : List String := ["זה", "וזה", "שוים", "בעבודת", "יוה\"כ", "ומצווים", "על", "הבתולה", "ואסורים", "על", "האלמנה", "ואינם", "מטמאים", "בקרוביהם", "ולא", "פורעים", "ולא", "פורמים", "ומחזירין", "הרוצח:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
inductive Duty where | errorBull | dayBull | tenth | otherService deriving DecidableEq
open Duty
abbrev required (oil current : Bool) (d : Duty) := match d with | errorBull => oil | dayBull | tenth => current | otherService => true

theorem textualCase (c : Bool) (d : Duty) :
    ((words.drop 6).take 3 = ["לא", "המרובה", "בבגדים"] ∧
     (words.drop 17).take 6 = ["אלא", "פר", "הבא", "על", "כל", "המצות"]) ∧
    (required true c d ≠ required false c d ↔ d = errorBull) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (o : Bool) (d : Duty) :
    ((words.drop 29).take 5 = ["אלא", "פר", "יוה\"כ", "ועשירית", "האיפה"] ∧
     (words.drop 34).take 5 = ["זה", "וזה", "שוים", "בעבודת", "יוה\"כ"]) ∧
    (required o true d ≠ required o false d ↔ d = dayBull ∨ d = tenth) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.TwoContrastsAmongHighPriests
