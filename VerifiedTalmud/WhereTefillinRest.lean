import VerifiedTalmud.Catalog
/-! 19b:1. The flag says whether there was a gap between mitre and forehead. They were placed there. -/
namespace Talmud.WhereTefillinRest
open Catalog

def words : List String := ["ששם", "מניחין", "תפילין:"]

abbrev interposes2589 (gap : Bool) : Bool := !gap

theorem textualCase  :
    ((words.drop 0).take 1 = ["ששם"]) ∧
    (interposes2589 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["מניחין", "תפילין:"]) ∧
    (interposes2589 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereTefillinRest
