import VerifiedTalmud.Catalog
/-! 20a:10–12. Group the two frankincense cases with incense and the three meal cases together. Limit the universe to the baraita’s listed groups. Portions covers the listed sacrificial fats. Burnt covers limbs and the bird burnt offering. -/
namespace Talmud.TheSaltRequirementBeyondMealOfferings
open Catalog

def paragraph10 : List String := ["מנין", "לרבות", "את", "הלבונה", "הבאה", "בפני", "עצמה", "ולבונה", "הבאה", "בבזיכין", "והקטרת"]
def paragraph11 : List String := ["מנחת", "כהנים", "ומנחת", "כהן", "משיח", "ומנחת", "נסכים", "אימורי", "חטאת", "ואימורי", "אשם", "ואימורי", "קדשי", "קדשים", "ואימורי", "קדשים", "קלים", "ואברי", "עולה", "ועולת", "העוף", "מנין"]
def paragraph12 : List String := ["תלמוד", "לומר", "(ויקרא", "ב,", "יג)", "על", "כל", "קרבנך", "תקריב", "מלח"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
inductive Group where | aromatics | meals | portions | burnt deriving DecidableEq
abbrev narrow (g : Group) := g = .meals
abbrev listed (g : Group) := g ∈ [Group.aromatics,.meals,.portions,.burnt]

theorem textualCase  :
    ((words.drop 3).take 8 = ["הלבונה", "הבאה", "בפני", "עצמה", "ולבונה", "הבאה", "בבזיכין", "והקטרת"] ∧
     (words.drop 11).take 7 = ["מנחת", "כהנים", "ומנחת", "כהן", "משיח", "ומנחת", "נסכים"] ∧
     (words.drop 38).take 5 = ["על", "כל", "קרבנך", "תקריב", "מלח"]) ∧
    (listed .aromatics ∧ listed .meals ∧ ¬ narrow .aromatics) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Group) :
    ((words.drop 18).take 4 = ["אימורי", "חטאת", "ואימורי", "אשם"] ∧
     (words.drop 28).take 5 = ["ואברי", "עולה", "ועולת", "העוף", "מנין"] ∧
     (words.drop 41).take 2 = ["תקריב", "מלח"]) ∧
    (listed g ∧ ¬ narrow g ↔ g ∈ [Group.aromatics,.portions,.burnt]) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheSaltRequirementBeyondMealOfferings
