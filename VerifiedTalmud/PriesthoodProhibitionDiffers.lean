import VerifiedTalmud.Catalog
/-! 82b:6. Hold. Differs. -/
namespace Talmud.PriesthoodProhibitionDiffers
open Catalog

def words : List String := ["ורבנן", "איסור", "כהונה", "שאני"]

abbrev differs5671 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ורבנן"]) ∧
    (differs5671 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["איסור", "כהונה", "שאני"]) ∧
    (differs5671 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriesthoodProhibitionDiffers
