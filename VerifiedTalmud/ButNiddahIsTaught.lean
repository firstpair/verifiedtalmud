import VerifiedTalmud.Catalog
/-! 30b:1. Asked. Niddah. -/
namespace Talmud.ButNiddahIsTaught
open Catalog

def words : List String := ["הא", "קתני", "נדה"]

abbrev taught5540 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["הא"]) ∧
    (taught5540 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["קתני", "נדה"]) ∧
    (taught5540 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ButNiddahIsTaught
