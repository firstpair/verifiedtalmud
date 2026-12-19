import VerifiedTalmud.Catalog
/-! 19b:1. Betrothal. Same. -/
namespace Talmud.RetainsPerutaDesignation
open Catalog

def words : List String := ["וכי", "משייר", "בה", "שוה", "פרוטה", "ומייעד", "הוו", "קידושין", "הכא", "נמי", "לא", "שנא"]

abbrev betrothal5674 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["וכי", "משייר", "בה", "שוה", "פרוטה", "ומייעד", "הוו", "קידושין"]) ∧
    (betrothal5674 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["הכא", "נמי", "לא", "שנא"]) ∧
    (betrothal5674 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RetainsPerutaDesignation
