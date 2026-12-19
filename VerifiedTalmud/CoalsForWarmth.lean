import VerifiedTalmud.Catalog
/-! 20b:5. Warmth. Dispute. -/
namespace Talmud.CoalsForWarmth
open Catalog

def words : List String := ["תנו", "רבנן", "החותה", "גחלים", "בשבת", "להתחמם", "בהם", "והובערו", "מאיליהן", "תני", "חדא", "חייב", "ותני", "אידך", "פטור", "הדתניא", "חייב", "קסבר", "מלאכה", "שאינה", "צריכה", "לגופה", "חייב", "עליה", "והא", "דתנא", "פטור", "קסבר", "מלאכה", "שאינה", "צריכה", "לגופה", "פטור", "עליה:"]

abbrev views5609 : Nat := 2

theorem textualCase  :
    ((words.drop 2).take 5 = ["החותה", "גחלים", "בשבת", "להתחמם", "בהם"]) ∧
    (views5609 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["תני", "חדא", "חייב", "ותני", "אידך", "פטור"]) ∧
    (views5609 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoalsForWarmth
