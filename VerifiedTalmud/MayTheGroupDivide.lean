import VerifiedTalmud.Catalog
/-! 89b:9. The flag says whether it concerns dividing the group. May members divide? -/
namespace Talmud.MayTheGroupDivide
open Catalog

def words : List String := ["איכא", "דאמרי", "הא", "לא", "איבעיא", "לן", "אלא", "הכי", "הוא", "דאיבעיא", "לן", "בני", "חבורה", "רשאין", "לחלק", "או", "אינן", "רשאין", "לחלק"]

abbrev asked2866 (divide : Bool) : Bool := divide

theorem textualCase  :
    ((words.drop 0).take 6 = ["איכא", "דאמרי", "הא", "לא", "איבעיא", "לן"]) ∧
    (asked2866 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["בני", "חבורה", "רשאין", "לחלק", "או", "אינן", "רשאין", "לחלק"]) ∧
    (asked2866 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MayTheGroupDivide
