import VerifiedTalmud.Catalog
/-! 138b:1. The flag says whether it has a roof. Yes. -/
namespace Talmud.BridegroomsCanopy
open Catalog

def words : List String := ["כילת", "חתנים", "מותר", "לנטותה", "ומותר", "לפורקה"]

abbrev permitted2782 (roofed : Bool) : Bool := !roofed

theorem textualCase  :
    ((words.drop 0).take 2 = ["כילת", "חתנים"]) ∧
    (permitted2782 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["מותר", "לנטותה", "ומותר", "לפורקה"]) ∧
    (permitted2782 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BridegroomsCanopy
