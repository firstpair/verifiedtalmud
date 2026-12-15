import VerifiedTalmud.Catalog
/-! 90a:7. The score models only the relative weight of the two stated considerations. First ignore atonement. Give atonement decisive weight as in the reply. The numbers are ordinal. -/
namespace Talmud.PriorityOfTheAtoningMealOffering
open Catalog

def words : List String := ["מנחת", "חוטא", "כו':", "אדרבה", "מנחת", "נדבה", "קודמת", "שכן", "טעונה", "שמן", "ולבונה", "אפ\"ה", "מנחת", "חוטא", "הבאה", "על", "חטא", "עדיפא", "דמכפרת"]

abbrev priority (atones oilIncense : Bool) : Nat := (if atones then 2 else 0) + (if oilIncense then 1 else 0)

theorem textualCase  :
    ((words.drop 3).take 8 = ["אדרבה", "מנחת", "נדבה", "קודמת", "שכן", "טעונה", "שמן", "ולבונה"]) ∧
    (priority false true > priority false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (ingredients : Bool) :
    ((words.drop 11).take 8 = ["אפ\"ה", "מנחת", "חוטא", "הבאה", "על", "חטא", "עדיפא", "דמכפרת"]) ∧
    (priority true false > priority false ingredients) := by
  refine ⟨by decide, ?_⟩
  cases ingredients <;> decide

end Talmud.PriorityOfTheAtoningMealOffering
