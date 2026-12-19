import VerifiedTalmud.Catalog
/-! 24b:1. He considered it. No. -/
namespace Talmud.DidHeConsiderItHere
open Catalog

def words : List String := ["חשובי", "אחשביה", "אלא", "הכא", "מי", "אחשביה"]

abbrev considered3962 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["חשובי", "אחשביה"]) ∧
    (considered3962 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["אלא", "הכא", "מי", "אחשביה"]) ∧
    (considered3962 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DidHeConsiderItHere
