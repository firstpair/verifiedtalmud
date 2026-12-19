import VerifiedTalmud.Catalog
/-! 119a:1. The latter clause. Leniently. -/
namespace Talmud.RefersToTheLatterClause
open Catalog

def words : List String := ["מדאמר", "בכל", "מקום", "ש\"מ", "אסיפא", "קאי", "ולקולא", "ש\"מ:"]

abbrev lenient3630 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מדאמר", "בכל", "מקום"]) ∧
    (lenient3630 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["ש\"מ", "אסיפא", "קאי", "ולקולא", "ש\"מ:"]) ∧
    (lenient3630 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RefersToTheLatterClause
