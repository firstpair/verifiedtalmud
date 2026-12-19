import VerifiedTalmud.Catalog
/-! 17b:1. Yes. None. -/
namespace Talmud.ThereIsNone
open Catalog

def words : List String := ["אין", "בו"]

abbrev none4701 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["אין"]) ∧
    (none4701 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["בו"]) ∧
    (none4701 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThereIsNone
