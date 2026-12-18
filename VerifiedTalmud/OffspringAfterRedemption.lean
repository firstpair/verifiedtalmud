import VerifiedTalmud.Catalog
/-! 31b:1. The flag says whether consecrated for the altar. Not so. -/
namespace Talmud.OffspringAfterRedemption
open Catalog

def words : List String := ["ולדן", "וחלבן", "אסור", "לאחר", "פדיונן", "והשוחטן", "בחוץ", "חייב", "אין", "נותנין", "מהן", "לאומנין", "בשכרן", "מה", "שאין", "כן", "בקדשי", "בדק", "הבית"]

abbrev forbidden2869 (altar : Bool) : Bool := altar

theorem textualCase  :
    ((words.drop 0).take 5 = ["ולדן", "וחלבן", "אסור", "לאחר", "פדיונן"]) ∧
    (forbidden2869 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["מה", "שאין", "כן", "בקדשי", "בדק", "הבית"]) ∧
    (forbidden2869 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OffspringAfterRedemption
