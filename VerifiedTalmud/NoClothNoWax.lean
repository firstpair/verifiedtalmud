import VerifiedTalmud.Catalog
/-! 148b:1. Leads to wringing. Impossible. -/
namespace Talmud.NoClothNoWax
open Catalog

def words : List String := ["ניפרוס", "סודרא", "אתי", "לידי", "סחיטה", "נכסייה", "בנכתמא", "זימנין", "דמיפסק", "ואתי", "למקטריה", "הלכך", "לא", "אפשר"]

abbrev possible3875 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["ניפרוס", "סודרא", "אתי", "לידי", "סחיטה"]) ∧
    (possible3875 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["הלכך", "לא", "אפשר"]) ∧
    (possible3875 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoClothNoWax
