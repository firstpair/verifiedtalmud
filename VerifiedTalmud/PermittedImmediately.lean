import VerifiedTalmud.Catalog
/-! 48a:1. Yes. Immediately. -/
namespace Talmud.PermittedImmediately
open Catalog

def words : List String := ["ומותר", "בה", "מיד"]

abbrev immediately4543 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ומותר"]) ∧
    (immediately4543 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["בה", "מיד"]) ∧
    (immediately4543 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittedImmediately
