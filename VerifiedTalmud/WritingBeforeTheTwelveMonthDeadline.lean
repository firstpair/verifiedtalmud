import VerifiedTalmud.Catalog
/-! 77a:4. Use completed months and assume no return. The aligned explanation contrasts requiring both acts after the term with Rabbi Yosei’s test of delivery alone. Assume the writing and delivery were already timely and postpone each by the same number of months. -/
namespace Talmud.WritingBeforeTheTwelveMonthDeadline
open Catalog

def words : List String := ["כתבו", "ותנו", "גט", "לאשתי", "אם", "לא", "באתי", "מכאן", "ועד", "י\"ב", "חדש", "כתבו", "כו':"]

abbrev valid (yosei : Bool) (written delivered : Nat) := 12 ≤ delivered ∧ (yosei = true ∨ 12 ≤ written)

theorem textualCase (w g : Nat) :
    ((words.drop 0).take 11 = ["כתבו", "ותנו", "גט", "לאשתי", "אם", "לא", "באתי", "מכאן", "ועד", "י\"ב", "חדש"]) ∧
    ((valid true w g ∧ ¬ valid false w g) ↔ w < 12 ∧ 12 ≤ g) := by
  refine ⟨by decide, ?_⟩
  simp [valid]; omega

theorem consequence (w g d : Nat) :
    ((words.drop 4).take 7 = ["אם", "לא", "באתי", "מכאן", "ועד", "י\"ב", "חדש"]) ∧
    (valid false w g → valid false (w+d) (g+d)) := by
  refine ⟨by decide, ?_⟩
  simp [valid]; omega

end Talmud.WritingBeforeTheTwelveMonthDeadline
