import VerifiedTalmud.Catalog
/-! 74a:1. Record consent and payment separately for each claimant. Both paid, so reversing the seller’s preference changes the full state while preserving the payment record. Exactly one payment was accepted willingly. The two possible assignments both satisfy the seller’s report. -/
namespace Talmud.TwoPaymentsAndAnUnknownPreference
open Catalog

def words : List String := ["וניחזי", "זוזי", "ממאן", "נקט", "לא", "צריכא", "דנקט", "מתרוייהו", "ואמר", "חד", "מדעתאי", "וחד", "בעל", "כורחי", "ולא", "ידיע", "הי", "מדעתו", "והי", "לא", "מדעתו"]

abbrev receipts176 (firstWilling : Bool) := ((firstWilling, true), (!firstWilling, true))
abbrev paid176 (w : Bool) := ((receipts176 w).1.2, (receipts176 w).2.2)

theorem textualCase (w : Bool) :
    ((words.drop 0).take 4 = ["וניחזי", "זוזי", "ממאן", "נקט"] ∧
     (words.drop 6).take 2 = ["דנקט", "מתרוייהו"]) ∧
    (paid176 w = paid176 (!w) ∧ receipts176 w ≠ receipts176 (!w)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 9).take 5 = ["חד", "מדעתאי", "וחד", "בעל", "כורחי"] ∧
     (words.drop 14).take 7 = ["ולא", "ידיע", "הי", "מדעתו", "והי", "לא", "מדעתו"]) ∧
    ((receipts176 w).1.1 ≠ (receipts176 w).2.1 ∧ paid176 w = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoPaymentsAndAnUnknownPreference
