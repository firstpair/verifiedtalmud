import VerifiedTalmud.Catalog
/-! 101b:1. Remain. Yes. -/
namespace Talmud.WornOutRemain
open Catalog

def words : List String := ["בלאותיה", "קיימין"]

abbrev remain4302 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בלאותיה"]) ∧
    (remain4302 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["קיימין"]) ∧
    (remain4302 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WornOutRemain
