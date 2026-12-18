import VerifiedTalmud.Catalog
/-! 21b:1. The number of days. Not a plague. -/
namespace Talmud.ThreeDeathsInThreeDays
open Catalog

def words : List String := ["ביום", "אחד", "או", "בארבעה", "ימים", "אין", "זה", "דבר"]

abbrev plague3039 (days : Nat) : Bool := days == 3

theorem textualCase  :
    ((words.drop 0).take 5 = ["ביום", "אחד", "או", "בארבעה", "ימים"]) ∧
    (plague3039 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["אין", "זה", "דבר"]) ∧
    (plague3039 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeDeathsInThreeDays
