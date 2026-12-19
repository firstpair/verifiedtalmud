import VerifiedTalmud.Catalog
/-! 79b:8. Asked. Bottomless. -/
namespace Talmud.BasketWithoutBottom
open Catalog

def words : List String := ["הכא", "במאי", "עסקינן", "בקופה", "שאין", "לה", "שוליים:"]

abbrev bottomless5047 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["הכא", "במאי", "עסקינן"]) ∧
    (bottomless5047 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["בקופה", "שאין", "לה", "שוליים:"]) ∧
    (bottomless5047 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BasketWithoutBottom
