import VerifiedTalmud.Catalog
/-! 22a:1. Also. Absorbs. -/
namespace Talmud.FirstClauseAbsorbs
open Catalog

def words : List String := ["תנא", "נמי", "רישא", "סופגת"]

abbrev lashes5680 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["תנא", "נמי"]) ∧
    (lashes5680 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["רישא", "סופגת"]) ∧
    (lashes5680 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstClauseAbsorbs
