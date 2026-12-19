import VerifiedTalmud.Catalog
/-! 42b:1. Both. Difficulty. -/
namespace Talmud.BothCasesTaught
open Catalog

def words : List String := ["והא", "בין", "בין", "קתני", "קשיא"]

abbrev difficult5525 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["והא", "בין", "בין", "קתני"]) ∧
    (difficult5525 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 1 = ["קשיא"]) ∧
    (difficult5525 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothCasesTaught
