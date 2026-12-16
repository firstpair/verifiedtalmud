import VerifiedTalmud.Catalog
/-! 39b:4. Measure remaining hair in days of growth according to the tradition cited here. The seven-day threshold corresponds to bending the tip to the root. This arithmetic measures a shortfall in growth units only. It does not decide the legal waiting period for intermediate lengths. -/
namespace Talmud.SevenDaysAndTheRemainingHair
open Catalog

def words : List String := ["וקים", "להו", "לרבנן", "כל", "ז'", "יומין", "אתיא", "מזייא", "כדי", "לכוף", "ראשו", "לעיקרו:"]

abbrev short128 (credit : Nat) := 7 - credit

theorem textualCase (d : Nat) :
    ((words.drop 0).take 12 = ["וקים", "להו", "לרבנן", "כל", "ז'", "יומין", "אתיא", "מזייא", "כדי", "לכוף", "ראשו", "לעיקרו:"]) ∧
    (short128 d = 0 ↔ 7 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold short128
  omega

theorem consequence (d : Nat) :
    ((words.drop 8).take 4 = ["כדי", "לכוף", "ראשו", "לעיקרו:"]) ∧
    (d ≤ 7 → d + short128 d = 7) := by
  refine ⟨by decide, ?_⟩
  unfold short128
  omega

end Talmud.SevenDaysAndTheRemainingHair
