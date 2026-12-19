import VerifiedTalmud.Catalog
/-! 14b:21. No haircut. Forbidden. -/
namespace Talmud.MournerNoHaircut
open Catalog

def words : List String := ["אבל", "אסור", "בתספורת", "מדקאמר", "להו", "רחמנא", "לבני", "אהרן", "(ויקרא", "י,", "ו)", "ראשיכם", "אל", "תפרעו", "מכלל", "דכולי", "עלמא", "אסור"]

abbrev haircut5171 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["אבל", "אסור", "בתספורת"]) ∧
    (haircut5171 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["מכלל", "דכולי", "עלמא", "אסור"]) ∧
    (haircut5171 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MournerNoHaircut
