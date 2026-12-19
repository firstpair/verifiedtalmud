import VerifiedTalmud.Catalog
/-! 83b:16. Asked. Even from the upper story. -/
namespace Talmud.EvenFromTheUpperStory
open Catalog

def words : List String := ["הא", "אפיקתיה", "אמר", "קרא", "תביאו", "ואפילו", "מן", "העלייה"]

abbrev upper3996 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["הא", "אפיקתיה"]) ∧
    (upper3996 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["תביאו", "ואפילו", "מן", "העלייה"]) ∧
    (upper3996 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenFromTheUpperStory
