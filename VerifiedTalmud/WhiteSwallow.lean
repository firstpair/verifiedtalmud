import VerifiedTalmud.Catalog
/-! 62a:8. This. Black ones. -/
namespace Talmud.WhiteSwallow
open Catalog

def words : List String := ["בשלמא", "למ\"ד", "בחיורא", "כרסה", "פליגי", "היינו", "דקתני", "זו", "היא", "סנונית", "לבנה", "אלא", "למ\"ד", "בדירוקא", "פליגי", "מאי", "זו", "היא", "סנונית", "לבנה", "לאפוקי", "דבתי", "דאוכמתי"]

abbrev white4725 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 4 = ["זו", "היא", "סנונית", "לבנה"]) ∧
    (white4725 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 3 = ["לאפוקי", "דבתי", "דאוכמתי"]) ∧
    (white4725 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhiteSwallow
