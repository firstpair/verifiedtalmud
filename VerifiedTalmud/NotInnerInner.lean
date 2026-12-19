import VerifiedTalmud.Catalog
/-! 43a:1. Not. Yes. -/
namespace Talmud.NotInnerInner
open Catalog

def words : List String := ["ולא", "תוך", "תוכו", "קמ\"ל"]

abbrev inner5685 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["ולא", "תוך", "תוכו"]) ∧
    (inner5685 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["קמ\"ל"]) ∧
    (inner5685 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotInnerInner
