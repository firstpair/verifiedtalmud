import VerifiedTalmud.Catalog
/-! 19a:13. Like two. A corner. -/
namespace Talmud.WallLikeTwoWalls
open Catalog

def words : List String := ["מ\"ט", "דר\"א", "בר\"ש", "כתיב", "(ויקרא", "יד)", "קיר", "וכתיב", "קירות", "איזהו", "קיר", "שהוא", "כשני", "קירות", "הוי", "אומר", "זה", "קרן", "זוית"]

abbrev corner4596 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 5 = ["איזהו", "קיר", "שהוא", "כשני", "קירות"]) ∧
    (corner4596 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["הוי", "אומר", "זה", "קרן", "זוית"]) ∧
    (corner4596 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WallLikeTwoWalls
