import VerifiedTalmud.Catalog
/-! 72b:17. Assume the destination price is higher. The promise adds precisely the difference over the origin price. Complete the baraita from 73a. At a fixed positive premium the prohibited loan classification turns on whether the buyer bears accidental transit loss. -/
namespace Talmud.DestinationPriceAndTransitRisk
open Catalog

def words : List String := ["תנו", "רבנן", "המוליך", "חבילה", "ממקום", "למקום", "מצאו", "חבירו", "ואמר", "לו", "תנה", "לי", "ואני", "אעלה", "לך", "כדרך", "שמעלין", "לך", "באותו", "מקום"]

abbrev premium152 (origin destination : Nat) := destination - origin
abbrev disputed152 (buyerRisk : Bool) (origin destination : Nat) := buyerRisk = true ∧ 0 < premium152 origin destination

theorem textualCase (o d : Nat) :
    ((words.drop 2).take 4 = ["המוליך", "חבילה", "ממקום", "למקום"] ∧
     (words.drop 12).take 8 = ["ואני", "אעלה", "לך", "כדרך", "שמעלין", "לך", "באותו", "מקום"]) ∧
    (o < d → o + premium152 o d = d ∧ 0 < premium152 o d) := by
  refine ⟨by decide, ?_⟩
  unfold premium152; omega

theorem consequence (o d : Nat) :
    ((words.drop 10).take 10 = ["תנה", "לי", "ואני", "אעלה", "לך", "כדרך", "שמעלין", "לך", "באותו", "מקום"]) ∧
    (o < d → disputed152 true o d ∧ ¬ disputed152 false o d) := by
  refine ⟨by decide, ?_⟩
  simp [disputed152,premium152]; omega

end Talmud.DestinationPriceAndTransitRisk
