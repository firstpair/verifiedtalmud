import VerifiedTalmud.Catalog
/-! 25a:4. Asked. Offer. -/
namespace Talmud.NotToStarveOfferings
open Catalog

def words : List String := ["מה", "תקנתן", "(דברים", "יב,", "כו)", "תשא", "ובאת", "אל", "המקום", "אשר", "יבחר", "ה'", "יכול", "יעלם", "לבית", "הבחירה", "וימנע", "מהם", "מים", "ומזון", "בשביל", "שימותו", "ת\"ל", "(דברים", "יב,", "כז)", "ועשית", "עולותיך", "הבשר", "והדם"]

abbrev offered5366 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 8 = ["יכול", "יעלם", "לבית", "הבחירה", "וימנע", "מהם", "מים", "ומזון"]) ∧
    (offered5366 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 4 = ["ועשית", "עולותיך", "הבשר", "והדם"]) ∧
    (offered5366 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotToStarveOfferings
