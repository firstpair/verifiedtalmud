import VerifiedTalmud.Catalog
/-! 63b:18. Assume each verse is assigned just once, either to the thief or to the bailee who falsely reports a theft. Assigning both to the bailee leaves the direct proof for the thief to be supplied elsewhere. -/
namespace Talmud.DoublePaymentVerseAllocation
open Catalog

def words : List String := ["בשלמא", "למאן", "דאמר", "חד", "בגנב", "וחד", "בטוען", "טענת", "גנב", "שפיר", "אלא", "למאן", "דאמר", "תרוייהו", "בטוען", "טענת", "גנב", "גנב", "עצמו", "מנא", "ליה"]

def versesForThief (versesForBailee : Nat) := 2 - versesForBailee

theorem textualCase  :
    ((words.drop 3).take 6 = ["חד", "בגנב", "וחד", "בטוען", "טענת", "גנב"]) ∧
    (versesForThief 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) (h : n ≤ 2) :
    ((words.drop 13).take 8 = ["תרוייהו", "בטוען", "טענת", "גנב", "גנב", "עצמו", "מנא", "ליה"]) ∧
    (versesForThief n = 0 ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold versesForThief
  omega

end Talmud.DoublePaymentVerseAllocation
