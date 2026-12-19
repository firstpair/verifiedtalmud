import VerifiedTalmud.Catalog
/-! 71a:1. Liable. Liable. -/
namespace Talmud.HeIsLiable
open Catalog

def words : List String := ["חייב:"]

abbrev liable3848 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["חייב:"]) ∧
    (liable3848 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["חייב:"]) ∧
    (liable3848 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeIsLiable
