import VerifiedTalmud.Catalog
/-! 124b:10. For an outstanding debt the proposal would let the note stand in for collection when deciding the firstborn’s additional share. Hold all other conditions fixed and measure collection at the father’s death. The actual ruling rejects treating the outstanding documented debt as possessed. -/
namespace Talmud.AClaimInWritingAndACollectedDebt
open Catalog

def words : List String := ["לעולם", "לרבנן", "ואצטריך", "סלקא", "דעתך", "אמינא", "מלוה", "כיון", "דנקיט", "שטרא", "כמאן", "דגביא", "דמיא", "קא", "משמע", "לן"]

abbrev extra487 (proposal note collected : Bool) := collected || (proposal && note)

theorem textualCase (n : Bool) :
    ((words.drop 6).take 7 = ["מלוה", "כיון", "דנקיט", "שטרא", "כמאן", "דגביא", "דמיא"]) ∧
    (extra487 true n false = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n c : Bool) :
    ((words.drop 13).take 3 = ["קא", "משמע", "לן"]) ∧
    (extra487 true n c ≠ extra487 false n c ↔ n = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

end Talmud.AClaimInWritingAndACollectedDebt
