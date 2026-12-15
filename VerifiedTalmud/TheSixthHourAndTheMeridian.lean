import VerifiedTalmud.Catalog
/-! 12b:7. Use the meridian as the case where neither an eastern nor a western inclination is clear. Keep Rav Adda bar Ahava’s generation open. Compare clear east and clear west indications in the simplified observation model. -/
namespace Talmud.TheSixthHourAndTheMeridian
open Catalog

def words : List String := ["אי", "הכי", "בשית", "נמי", "ניכול", "אמר", "רב", "אדא", "בר", "אהבה", "שית", "יומא", "בקרנתא", "קאי"]

abbrev compatible (east west : Bool) := !(east && west)
abbrev distinguishable (east west : Bool) := east || west

theorem textualCase  :
    ((words.drop 0).take 5 = ["אי", "הכי", "בשית", "נמי", "ניכול"] ∧
     (words.drop 5).take 9 = ["אמר", "רב", "אדא", "בר", "אהבה", "שית", "יומא", "בקרנתא", "קאי"]) ∧
    (compatible false false = true ∧ distinguishable false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e w : Bool) :
    ((words.drop 10).take 4 = ["שית", "יומא", "בקרנתא", "קאי"]) ∧
    ((compatible e w = true ∧ distinguishable e w = true) ↔ e ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.TheSixthHourAndTheMeridian
