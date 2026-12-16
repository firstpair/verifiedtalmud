import VerifiedTalmud.Catalog
/-! 9a:1. The alternatives on the preceding page are the animal offerings together or the bird burnt offering. The question would add a third route for a convert. The restrictive word excludes the meal offering while leaving the earlier alternatives intact. -/
namespace Talmud.TheMealOfferingLeftOutside
open Catalog

def words : List String := ["יכול", "שאני", "מרבה", "אפילו", "מנחה", "ת\"ל", "כן"]

abbrev options628 (includeMeal : Bool) := ["animal pair","bird burnt offering"] ++ (if includeMeal then ["meal offering"] else [])

theorem textualCase  :
    ((words.drop 0).take 5 = ["יכול", "שאני", "מרבה", "אפילו", "מנחה"]) ∧
    ((options628 true).length = 3 ∧ "meal offering" ∈ options628 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["ת\"ל", "כן"]) ∧
    ("meal offering" ∉ options628 false ∧ (options628 true).take 2 = options628 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMealOfferingLeftOutside
