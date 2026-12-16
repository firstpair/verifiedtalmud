import VerifiedTalmud.Catalog
/-! 39b:3. Use successive start and finish times. Each utterance has nonnegative duration and each new speaker waits for the preceding speaker to finish. The interval from the end of one blessing to the start of the next must accommodate the entire communal response. -/
namespace Talmud.TheCallTheBlessingAndAmen
open Catalog

def words : List String := ["ואין", "הכהנים", "רשאין", "להתחיל", "בברכה", "עד", "שיכלה", "דיבור", "מפי", "הקורא", "ואין", "הצבור", "רשאין", "לענות", "אמן", "עד", "שתכלה", "ברכה", "מפי", "הכהנים", "ואין", "הכהנים", "רשאין", "להתחיל", "בברכה", "אחרת", "עד", "שיכלה", "אמן", "מפי", "הצבור"]

abbrev order284 (callEnd startBless endBless startAmen endAmen nextBless : Nat) := callEnd ≤ startBless ∧ startBless ≤ endBless ∧ endBless ≤ startAmen ∧ startAmen ≤ endAmen ∧ endAmen ≤ nextBless

theorem textualCase (c b e a f n : Nat) :
    ((words.drop 5).take 5 = ["עד", "שיכלה", "דיבור", "מפי", "הקורא"] ∧
     (words.drop 15).take 5 = ["עד", "שתכלה", "ברכה", "מפי", "הכהנים"]) ∧
    (order284 c b e a f n → c ≤ a ∧ e ≤ a) := by
  refine ⟨by decide, ?_⟩
  unfold order284
  omega

theorem consequence (c b e a f n : Nat) :
    ((words.drop 20).take 11 = ["ואין", "הכהנים", "רשאין", "להתחיל", "בברכה", "אחרת", "עד", "שיכלה", "אמן", "מפי", "הצבור"]) ∧
    (order284 c b e a f n → f - a ≤ n - e) := by
  refine ⟨by decide, ?_⟩
  unfold order284
  omega

end Talmud.TheCallTheBlessingAndAmen
