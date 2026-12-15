import VerifiedTalmud.Catalog
/-! 61a:16–17. Count the two cited references to remaining oil and the single reference to the meal offering. Test the initial proposal. The reply appeals to two successive references for oil to explain the status of the final application. Count only the expressions under comparison. -/
namespace Talmud.TwoExpressionsForTheRemainingOil
open Catalog

def paragraph16 : List String := ["אמר", "מר", "מתנות", "הראש", "אין", "מעכבות", "מאי", "טעמא", "אילימא", "משום", "דכתיב", "(ויקרא", "יד,", "כט)", "והנותר", "מן", "השמן", "אלא", "מעתה", "(ויקרא", "ב,", "ג)", "והנותרת", "מן", "המנחה", "הכי", "נמי", "דלא", "מעכבי"]
def paragraph17 : List String := ["שאני", "התם", "דכתיב", "(ויקרא", "יד,", "יז)", "ומיתר", "והנותר"]

def words : List String := paragraph16 ++ paragraph17
abbrev single (mentions : Nat) := 1 ≤ mentions
abbrev repeatedTerm (mentions : Nat) := 2 ≤ mentions

theorem textualCase  :
    ((words.drop 14).take 3 = ["והנותר", "מן", "השמן"] ∧
     (words.drop 22).take 3 = ["והנותרת", "מן", "המנחה"]) ∧
    (single 2 ∧ single 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 29).take 3 = ["שאני", "התם", "דכתיב"] ∧
     (words.drop 35).take 2 = ["ומיתר", "והנותר"]) ∧
    ((single n ∧ ¬ repeatedTerm n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold single repeatedTerm; omega

end Talmud.TwoExpressionsForTheRemainingOil
