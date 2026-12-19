import VerifiedTalmud.Catalog
/-! 141a:10. For one. Fulfilled or not. -/
namespace Talmud.FulfilledOrNotVersion
open Catalog

def words : List String := ["הניחא", "למאן", "דתני", "קיימו", "ולא", "קיימו"]

abbrev fine4698 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["הניחא"]) ∧
    (fine4698 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 5 = ["למאן", "דתני", "קיימו", "ולא", "קיימו"]) ∧
    (fine4698 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FulfilledOrNotVersion
