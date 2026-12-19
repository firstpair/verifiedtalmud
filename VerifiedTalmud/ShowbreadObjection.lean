import VerifiedTalmud.Catalog
/-! 46b:11. Yes. Showbread. -/
namespace Talmud.ShowbreadObjection
open Catalog

def words : List String := ["איתיביה", "לחם", "הפנים"]

abbrev objected5688 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איתיביה"]) ∧
    (objected5688 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["לחם", "הפנים"]) ∧
    (objected5688 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShowbreadObjection
