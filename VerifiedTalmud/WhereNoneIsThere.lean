import VerifiedTalmud.Catalog
/-! 27a:26. We learned. The flag says whether none is there. -/
namespace Talmud.WhereNoneIsThere
open Catalog

def words : List String := ["אמר", "להו", "תנינא", "בד\"א", "בשאין", "שם"]

abbrev applies3717 (noneThere : Bool) : Bool := noneThere

theorem textualCase  :
    ((words.drop 0).take 3 = ["אמר", "להו", "תנינא"]) ∧
    (applies3717 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["בד\"א", "בשאין", "שם"]) ∧
    (applies3717 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereNoneIsThere
