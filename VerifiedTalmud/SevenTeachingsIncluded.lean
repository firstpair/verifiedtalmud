import VerifiedTalmud.Catalog
/-! 54a:9. A number of rulings. Seven. -/
namespace Talmud.SevenTeachingsIncluded
open Catalog

def words : List String := ["זה", "הכלל:", "לאתויי", "מאי", "לאתויי", "שב", "שמעתתא"]

abbrev added2504 : Nat := 7

theorem textualCase  :
    ((words.drop 0).take 4 = ["זה", "הכלל:", "לאתויי", "מאי"]) ∧
    (added2504 > 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["לאתויי", "שב", "שמעתתא"]) ∧
    (added2504 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenTeachingsIncluded
