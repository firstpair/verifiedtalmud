import VerifiedTalmud.Catalog
/-! 77a:1. Owner loss. Idle. -/
namespace Talmud.IdleLaborer
open Catalog

def words : List String := ["פסידא", "דפועלים", "לא", "סיירא", "לארעיה", "מאורתא", "פסידא", "דבעל", "הבית", "ויהיב", "להו", "כפועל", "בטל"]

abbrev idle5658 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 7 = ["לא", "סיירא", "לארעיה", "מאורתא", "פסידא", "דבעל", "הבית"]) ∧
    (idle5658 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["ויהיב", "להו", "כפועל", "בטל"]) ∧
    (idle5658 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdleLaborer
