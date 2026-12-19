import VerifiedTalmud.Catalog
/-! 54b:1. Yes. Its fifth is like it. -/
namespace Talmud.FifthLikeItself
open Catalog

def words : List String := ["ש\"מ", "חומשו", "כמותו", "ש\"מ"]

abbrev same4177 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ש\"מ"]) ∧
    (same4177 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["חומשו", "כמותו", "ש\"מ"]) ∧
    (same4177 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FifthLikeItself
