import VerifiedTalmud.Catalog
/-! 12b:1. The flag says whether the burning counts. The burning is effective. -/
namespace Talmud.BurningEffectiveForRemainder
open Catalog

def words : List String := ["או", "כזית", "אשירים", "בקמיצה", "נמי", "לאכול", "שירים", "לא", "תני", "או", "כזית", "וקתני", "סיפא", "פיגול", "וחייבין", "עליו", "כרת", "אלמא", "מהניא", "להו", "הקטרה"]

abbrev piggul3290 (burning : Bool) : Bool := burning

theorem textualCase  :
    ((words.drop 0).take 3 = ["או", "כזית", "אשירים"]) ∧
    (piggul3290 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["אלמא", "מהניא", "להו", "הקטרה"]) ∧
    (piggul3290 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurningEffectiveForRemainder
