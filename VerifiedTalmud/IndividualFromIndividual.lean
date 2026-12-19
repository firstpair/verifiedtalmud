import VerifiedTalmud.Catalog
/-! 93b:1. The flag says whether from the community. No. -/
namespace Talmud.IndividualFromIndividual
open Catalog

def words : List String := ["דנין", "יחיד", "מיחיד", "ואין", "דנין", "יחיד", "מציבור"]

abbrev derive4346 (community : Bool) : Bool := !community

theorem textualCase  :
    ((words.drop 0).take 3 = ["דנין", "יחיד", "מיחיד"]) ∧
    (derive4346 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["ואין", "דנין", "יחיד", "מציבור"]) ∧
    (derive4346 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndividualFromIndividual
