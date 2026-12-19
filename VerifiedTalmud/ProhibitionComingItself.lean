import VerifiedTalmud.Catalog
/-! 24a:1. The flag says whether by itself. Not. -/
namespace Talmud.ProhibitionComingItself
open Catalog

def words : List String := ["באיסור", "הבא", "מאליו", "באיסור", "הבא", "על", "ידי", "עצמו", "לא", "אמרינן"]

abbrev applies5636 (byItself : Bool) : Bool := byItself

theorem textualCase  :
    ((words.drop 0).take 3 = ["באיסור", "הבא", "מאליו"]) ∧
    (applies5636 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 7 = ["באיסור", "הבא", "על", "ידי", "עצמו", "לא", "אמרינן"]) ∧
    (applies5636 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProhibitionComingItself
