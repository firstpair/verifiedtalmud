import VerifiedTalmud.Catalog
/-! 76b:1. Assume the components can serve together as a merchant’s sample and use integral units of the same carrying measure. Once combination is admitted the shortfall is truncated at zero. -/
namespace Talmud.MerchantSampleCombinesAmounts
open Catalog

def words : List String := ["ה\"נ", "חזיא", "לדוגמא:"]

abbrev meets (a b threshold : Nat) := threshold ≤ a + b

theorem textualCase (a t : Nat) :
    ((words.drop 0).take 3 = ["ה\"נ", "חזיא", "לדוגמא:"]) ∧
    (0 < a → a < t → a < t ∧ t-a < t ∧ meets a (t-a) t) := by
  refine ⟨by decide, ?_⟩
  unfold meets; omega

theorem consequence (a b t : Nat) :
    ((words.drop 1).take 2 = ["חזיא", "לדוגמא:"]) ∧
    (meets a b t ↔ t-a ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold meets; omega

end Talmud.MerchantSampleCombinesAmounts
