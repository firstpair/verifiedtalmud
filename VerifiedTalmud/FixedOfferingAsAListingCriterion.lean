import VerifiedTalmud.Catalog
/-! 24b:17. Restrict the domain to otherwise eligible liabilities in this alternative answer. Use some true for fixed, some false for sliding scale and none for no offering and exhibit liability compatible with omission. -/
namespace Talmud.FixedOfferingAsAListingCriterion
open Catalog

def words : List String := ["איבעית", "אימא", "כי", "קתני", "קרבן", "קבוע", "קרבן", "עולה", "ויורד", "לא", "קתני"]

abbrev listed (offering : Option Bool) := offering == some true

theorem textualCase  :
    ((words.drop 2).take 4 = ["כי", "קתני", "קרבן", "קבוע"]) ∧
    (listed (some true) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["קרבן", "עולה", "ויורד", "לא", "קתני"]) ∧
    (listed (some false) = listed none ∧ (some false : Option Bool) ≠ none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FixedOfferingAsAListingCriterion
