import VerifiedTalmud.Catalog
/-! 34a:13. The flag says whether the case is a needle in the wall. A needle in the second stomach. -/
namespace Talmud.NeedleInTheWall
open Catalog

def words : List String := ["למאי", "נפקא", "מינה", "למחט", "הנמצא", "בעובי", "בית", "הכוסות"]

abbrev differs2789 (needle : Bool) : Bool := needle

theorem textualCase  :
    ((words.drop 0).take 3 = ["למאי", "נפקא", "מינה"]) ∧
    (differs2789 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["למחט", "הנמצא", "בעובי", "בית", "הכוסות"]) ∧
    (differs2789 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeedleInTheWall
