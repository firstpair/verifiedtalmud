import VerifiedTalmud.Catalog
/-! 60a:12–13. Use zero elapsed days for the first day of the thirty-day interval and fix payment at two hundred zuz. Assume actual display. Distinguish one’s own funds from money on the money changer’s table. -/
namespace Talmud.PaymentPossessionAndDisplay
open Catalog

def paragraph12 : List String := ["מתני׳", "האומר", "לאשה", "הרי", "את", "מקודשת", "לי", "על", "מנת", "שאתן", "לך", "מאתים", "זוז", "הרי", "זו", "מקודשת", "והוא", "יתן", "על", "מנת", "שאתן", "לך", "מכאן", "ועד", "ל'", "יום", "נתן", "לה", "בתוך", "שלשים", "מקודשת", "ואם", "לאו", "אינה", "מקודשת"]
def paragraph13 : List String := ["ע\"מ", "שיש", "לי", "מאתים", "זוז", "הרי", "זו", "מקודשת", "ויש", "לו", "על", "מנת", "שאראך", "מאתים", "זוז", "הרי", "זו", "מקודשת", "ויראה", "לה", "ואם", "הראה", "על", "השלחן", "אינה", "מקודשת"]

def words : List String := paragraph12 ++ paragraph13
abbrev paidInTime (amount elapsed : Nat) := 200 ≤ amount ∧ elapsed < 30
abbrev shown (amount : Nat) (own : Bool) := 200 ≤ amount ∧ own = true

theorem textualCase (d : Nat) :
    ((words.drop 7).take 6 = ["על", "מנת", "שאתן", "לך", "מאתים", "זוז"] ∧
     (words.drop 26).take 9 = ["נתן", "לה", "בתוך", "שלשים", "מקודשת", "ואם", "לאו", "אינה", "מקודשת"]) ∧
    (paidInTime 200 d ↔ d ≤ 29) := by
  refine ⟨by decide, ?_⟩
  unfold paidInTime
  omega

theorem consequence (n : Nat) :
    ((words.drop 35).take 5 = ["ע\"מ", "שיש", "לי", "מאתים", "זוז"] ∧
     (words.drop 53).take 8 = ["ויראה", "לה", "ואם", "הראה", "על", "השלחן", "אינה", "מקודשת"]) ∧
    ((shown n true ∧ ¬ shown n false) ↔ 200 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [shown]

end Talmud.PaymentPossessionAndDisplay
