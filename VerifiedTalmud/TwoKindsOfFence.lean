import VerifiedTalmud.Catalog
/-! 20a:1. Two kinds. Two kinds of fence. -/
namespace Talmud.TwoKindsOfFence
open Catalog

def words : List String := ["תרי", "גווני", "אילן", "הכא", "נמי", "תרי", "גווני", "גדר"]

abbrev kinds4109 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 3 = ["תרי", "גווני", "אילן"]) ∧
    (kinds4109 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["הכא", "נמי", "תרי", "גווני", "גדר"]) ∧
    (kinds4109 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoKindsOfFence
