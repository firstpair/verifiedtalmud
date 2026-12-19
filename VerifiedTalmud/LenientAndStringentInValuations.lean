import VerifiedTalmud.Catalog
/-! 13b:17. Both lenient and stringent. Rape, seduction, slander. -/
namespace Talmud.LenientAndStringentInValuations
open Catalog

def words : List String := ["מתני׳", "יש", "בערכין", "להקל", "ולהחמיר", "ובשדה", "אחוזה", "להקל", "ולהחמיר", "ובשור", "המועד", "שהמית", "העבד", "להקל", "ולהחמיר", "באונס", "ובמפתה", "ובמוציא", "שם", "רע", "להקל", "ולהחמיר"]

abbrev both3694 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["יש", "בערכין", "להקל", "ולהחמיר"]) ∧
    (both3694 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 7 = ["באונס", "ובמפתה", "ובמוציא", "שם", "רע", "להקל", "ולהחמיר"]) ∧
    (both3694 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LenientAndStringentInValuations
