import VerifiedTalmud.Catalog
/-! 11a:1. The flag says whether the reverse case is raised. It is a question. -/
namespace Talmud.TheOppositeCase
open Catalog

def words : List String := ["איפכא", "מאי"]

abbrev asked2629 (opposite : Bool) : Bool := opposite

theorem textualCase  :
    ((words.drop 0).take 1 = ["איפכא"]) ∧
    (asked2629 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["מאי"]) ∧
    (asked2629 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOppositeCase
