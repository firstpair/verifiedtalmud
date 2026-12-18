import VerifiedTalmud.Catalog
/-! 28b:1. The flag says whether a third festival follows. A third festival comes. -/
namespace Talmud.ThirdFestivalComes
open Catalog

def words : List String := ["אתיא", "לאחלופי", "בראשון", "הא", "קא", "אתי", "רגל", "שלישי"]

abbrev problem3408 (thirdComes : Bool) : Bool := !thirdComes

theorem textualCase  :
    ((words.drop 0).take 3 = ["אתיא", "לאחלופי", "בראשון"]) ∧
    (problem3408 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["הא", "קא", "אתי", "רגל", "שלישי"]) ∧
    (problem3408 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdFestivalComes
