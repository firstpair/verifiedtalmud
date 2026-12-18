import VerifiedTalmud.Catalog
/-! 11a:1. The flag says whether they finished the story. Finish it before him. -/
namespace Talmud.TheyDidNotFinishTheStory
open Catalog

def words : List String := ["דלא", "סיימוה", "קמיה"]

abbrev informed2905 (finished : Bool) : Bool := finished

theorem textualCase  :
    ((words.drop 0).take 1 = ["דלא"]) ∧
    (informed2905 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["סיימוה", "קמיה"]) ∧
    (informed2905 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheyDidNotFinishTheStory
