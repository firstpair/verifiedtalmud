import VerifiedTalmud.Catalog
/-! 69a:15. Not sold. Not sold. -/
namespace Talmud.GraftedCarobNotSold
open Catalog

def words : List String := ["ולא", "את", "חרוב", "המורכב", "ולא", "סדן", "השקמה", "וכו':"]

abbrev sold5130 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולא", "את", "חרוב", "המורכב"]) ∧
    (sold5130 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ולא", "סדן", "השקמה", "וכו':"]) ∧
    (sold5130 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GraftedCarobNotSold
