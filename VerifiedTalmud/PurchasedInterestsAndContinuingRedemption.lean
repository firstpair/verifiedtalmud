import VerifiedTalmud.Catalog
/-! 26b:16. Consider the interest retained by the original family after Jubilee. An attempted dedication of that interest cannot make it pass from the purchaser to the priests. Compare ordinary redemption up to the Jubilee with the continuing right of priests and Levites. Only the latter extends beyond the boundary. -/
namespace Talmud.PurchasedInterestsAndContinuingRedemption
open Catalog

def words : List String := ["שדה", "מקנה", "אינה", "יוצאה", "לכהנים", "ביובל", "שאין", "אדם", "מקדיש", "דבר", "שאינו", "שלו", "הכהנים", "והלוים", "מקדישין", "לעולם", "וגואלין", "לעולם", "בין", "לפני", "היובל", "בין", "לאחר", "היובל:"]
def context27ap2 : List String := ["הכהנים", "והלוים", "מקדישין", "לעולם", "וכו':", "בשלמא", "גואלין", "אצטריך", "לאפוקי", "מדישראל", "דלא", "פרקי", "אלא", "עד", "יובל", "קא", "משמע", "לן", "דכהנים", "ולוים", "גואלין", "לעולם", "אלא", "מקדישין", "מאי", "איריא", "כהנים", "ולוים", "אפי'", "ישראל", "נמי"]


def conveyed (owns promised : Bool) := owns && promised
def redeem (priestOrLevite before : Bool) := priestOrLevite || before

theorem limited (p : Bool) :
    ((words.drop 0).take 6 = ["שדה", "מקנה", "אינה", "יוצאה", "לכהנים", "ביובל"] ∧
     (words.drop 6).take 6 = ["שאין", "אדם", "מקדיש", "דבר", "שאינו", "שלו"]) ∧
    (conveyed false p = false ∧ conveyed true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem perpetual (before : Bool) :
    ((context27ap2.drop 10).take 5 = ["דלא", "פרקי", "אלא", "עד", "יובל"] ∧
     (words.drop 12).take 6 = ["הכהנים", "והלוים", "מקדישין", "לעולם", "וגואלין", "לעולם"]) ∧
    (redeem true before ≠ redeem false before ↔ before = false) := by
  refine ⟨by decide, ?_⟩
  cases before <;> decide

end Talmud.PurchasedInterestsAndContinuingRedemption
