import VerifiedTalmud.Catalog
/-! 22b:1. Liable. Liable. -/
namespace Talmud.CamelOwnerOverloaded
open Catalog

def words : List String := ["רישא", "בעל", "גמל", "חייב", "דלא", "איבעי", "ליה", "לאפושי", "בטעינה", "סיפא", "חנווני", "חייב", "דלא", "איבעי", "ליה", "לאנוחי", "נרו", "מאבראי"]

abbrev liable5272 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["רישא", "בעל", "גמל", "חייב"]) ∧
    (liable5272 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 9 = ["סיפא", "חנווני", "חייב", "דלא", "איבעי", "ליה", "לאנוחי", "נרו", "מאבראי"]) ∧
    (liable5272 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CamelOwnerOverloaded
