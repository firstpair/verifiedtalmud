import VerifiedTalmud.Catalog
/-! 74b:1. Count the other pomegranates. Two plus it. -/
namespace Talmud.TwoAndItMakeAMajority
open Catalog

def words : List String := ["מ\"ש", "שלשה", "דאיכא", "רובא", "שנים", "נמי", "איכא", "רובא", "מאי", "ג'", "דקתני", "תרתי", "והוא"]

abbrev nullified2709 (others : Nat) : Bool := others ≥ 2

theorem textualCase  :
    ((words.drop 0).take 8 = ["מ\"ש", "שלשה", "דאיכא", "רובא", "שנים", "נמי", "איכא", "רובא"]) ∧
    (nullified2709 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["מאי", "ג'", "דקתני", "תרתי", "והוא"]) ∧
    (nullified2709 2 = true ∧ nullified2709 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAndItMakeAMajority
