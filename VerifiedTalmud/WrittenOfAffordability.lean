import VerifiedTalmud.Catalog
/-! 11a:1. The flag says whether the case is a valuation vow. Only there. -/
namespace Talmud.WrittenOfAffordability
open Catalog

def words : List String := ["בהשג", "יד", "כתיב"]

abbrev byMeans2496 (valuationVow : Bool) : Bool := valuationVow

theorem textualCase  :
    ((words.drop 0).take 2 = ["בהשג", "יד"]) ∧
    (byMeans2496 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["כתיב"]) ∧
    (byMeans2496 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WrittenOfAffordability
