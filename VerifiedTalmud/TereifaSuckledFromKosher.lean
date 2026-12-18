import VerifiedTalmud.Catalog
/-! 116b:1. The flag says whether the milk came from a kosher animal. Permitted; it is gathered in its stomach. -/
namespace Talmud.TereifaSuckledFromKosher
open Catalog

def words : List String := ["אם", "יש", "בנותן", "טעם", "הרי", "זו", "אסורה", "כשרה", "שינקה", "מן", "הטרפה", "קבתה", "אסורה", "טרפה", "שינקה", "מן", "הכשרה", "קבתה", "מותרת", "מפני", "שכנוס", "במעיה:"]

abbrev permitted3281 (milkFromKosher : Bool) : Bool := milkFromKosher

theorem textualCase  :
    ((words.drop 7).take 6 = ["כשרה", "שינקה", "מן", "הטרפה", "קבתה", "אסורה"]) ∧
    (permitted3281 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 9 = ["טרפה", "שינקה", "מן", "הכשרה", "קבתה", "מותרת", "מפני", "שכנוס", "במעיה:"]) ∧
    (permitted3281 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TereifaSuckledFromKosher
