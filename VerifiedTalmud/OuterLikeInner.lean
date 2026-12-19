import VerifiedTalmud.Catalog
/-! 10b:1. Sin offering. Like inner. -/
namespace Talmud.OuterLikeInner
open Catalog

def words : List String := ["חטאת", "הכפורים", "ואיתקוש", "חיצון", "לפנימי:"]

abbrev juxtaposed5319 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["חטאת", "הכפורים"]) ∧
    (juxtaposed5319 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["ואיתקוש", "חיצון", "לפנימי:"]) ∧
    (juxtaposed5319 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OuterLikeInner
