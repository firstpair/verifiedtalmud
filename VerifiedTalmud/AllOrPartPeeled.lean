import VerifiedTalmud.Catalog
/-! 36a:1. The flag says whether all was peeled. Fit. -/
namespace Talmud.AllOrPartPeeled
open Catalog

def words : List String := ["הא", "בכולה", "הא", "במקצתה:"]

abbrev fit2790 (allPeeled : Bool) : Bool := !allPeeled

theorem textualCase  :
    ((words.drop 0).take 2 = ["הא", "בכולה"]) ∧
    (fit2790 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["הא", "במקצתה:"]) ∧
    (fit2790 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllOrPartPeeled
