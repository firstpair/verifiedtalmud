import VerifiedTalmud.Catalog
/-! 37b:1. The challenge extends the exemption for a ravaged infant. The reply instead applies the per-skull assessment in this case, confirming the elder’s amount on 37a. For the two counts compared here each skull adds five sela. -/
namespace Talmud.RedemptionCountedByTheSkull
open Catalog

def words : List String := ["(במדבר", "יח,", "טו)", "אך", "חלק", "שאני", "הכא", "דבגולגולת", "תלא", "רחמנא"]

abbrev redemption715 (skulls : Nat) := 5 * skulls

theorem textualCase  :
    ((words.drop 3).take 2 = ["אך", "חלק"] ∧
     (words.drop 5).take 5 = ["שאני", "הכא", "דבגולגולת", "תלא", "רחמנא"]) ∧
    (redemption715 2 = 10 ∧ redemption715 2 ≠ 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 5).take 5 = ["שאני", "הכא", "דבגולגולת", "תלא", "רחמנא"]) ∧
    (1 ≤ n → n ≤ 2 → redemption715 n - redemption715 1 = 5 * (n - 1)) := by
  refine ⟨by decide, ?_⟩
  unfold redemption715
  omega

end Talmud.RedemptionCountedByTheSkull
