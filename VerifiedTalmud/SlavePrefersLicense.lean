import VerifiedTalmud.Catalog
/-! 13a:4. Free woman. Prefers license. -/
namespace Talmud.SlavePrefersLicense
open Catalog

def words : List String := ["אדרבה", "הרי", "הוא", "מתירו", "בבת", "חורין", "עבדא", "בהפקירא", "ניחא", "ליה", "זילא", "ליה", "שכיחא", "ליה", "פריצה", "ליה:"]

abbrev prefers4198 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אדרבה", "הרי", "הוא", "מתירו", "בבת", "חורין"]) ∧
    (prefers4198 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["עבדא", "בהפקירא", "ניחא", "ליה"]) ∧
    (prefers4198 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlavePrefersLicense
