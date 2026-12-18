import VerifiedTalmud.Catalog
/-! 34a:8. The mnemonic in 34a:7 counts five shared features with the oath on a deposit: sin, intention, claim, denial and the past. The three listed here are sin-offering, descent to a sliding-scale offering and the fifth. Keep the count of features shared with the deposit fixed at five. -/
namespace Talmud.MoreSharedFeaturesWithTheDeposit
open Catalog

def words : List String := ["אדרבה", "מביטוי", "הוה", "ליה", "למילף", "שכן", "חטאת", "שירדה", "לחומש", "הנך", "נפישן:"]

abbrev prevails2168 (deposit utterance : Nat) := utterance < deposit

theorem textualCase  :
    ((words.drop 6).take 5 = ["חטאת", "שירדה", "לחומש", "הנך", "נפישן:"]) ∧
    (prevails2168 5 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Nat) :
    ((words.drop 6).take 3 = ["חטאת", "שירדה", "לחומש"]) ∧
    (prevails2168 5 (3 + k) ↔ k < 2) := by
  refine ⟨by decide, ?_⟩
  unfold prevails2168
  omega

end Talmud.MoreSharedFeaturesWithTheDeposit
