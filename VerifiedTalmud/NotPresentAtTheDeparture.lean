import VerifiedTalmud.Catalog
/-! 25a:6. The flag says whether he stood there when the soul departed. When present at the departure. -/
namespace Talmud.NotPresentAtTheDeparture
open Catalog

def words : List String := ["דלא", "קאי", "התם", "בשעת", "יציאת", "נשמה"]

abbrev mustRend2541 (present : Bool) : Bool := present

theorem textualCase  :
    ((words.drop 0).take 3 = ["דלא", "קאי", "התם"]) ∧
    (mustRend2541 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["בשעת", "יציאת", "נשמה"]) ∧
    (mustRend2541 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotPresentAtTheDeparture
