import VerifiedTalmud.Catalog
/-! 72b:1. Forbidden. Not owner’s. -/
namespace Talmud.SlaughterPartialForbids
open Catalog

def words : List String := ["דאי", "ס\"ד", "דאורייתא", "מכי", "שחיט", "לה", "פורתא", "אסרה", "אידך", "לאו", "דמרה", "קא", "טבח"]

abbrev ownersAnimal5408 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 5 = ["מכי", "שחיט", "לה", "פורתא", "אסרה"]) ∧
    (ownersAnimal5408 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["אידך", "לאו", "דמרה", "קא", "טבח"]) ∧
    (ownersAnimal5408 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughterPartialForbids
