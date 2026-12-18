import VerifiedTalmud.Catalog
/-! 24b:1. The flag says whether a verse is read with what precedes and follows. No. -/
namespace Talmud.BeforeAndAfter
open Catalog

def words : List String := ["במקרא", "נדרש", "לפניו", "ולאחריו", "קמיפלגי"]

abbrev interprets2978 (both : Bool) : Bool := both

theorem textualCase  :
    ((words.drop 0).take 4 = ["במקרא", "נדרש", "לפניו", "ולאחריו"]) ∧
    (interprets2978 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 1 = ["קמיפלגי"]) ∧
    (interprets2978 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeforeAndAfter
