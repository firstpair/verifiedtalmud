import VerifiedTalmud.Catalog
/-! 47b:1. This. Among the hardest. -/
namespace Talmud.AmongHardestServices
open Catalog

def words : List String := ["ובמחבת", "ובמרחשת", "מוחק", "בגודלו", "מלמעלה", "ובאצבעו", "קטנה", "מלמטה", "וזו", "היא", "עבודה", "קשה", "שבמקדש", "זו", "היא", "ותו", "לא", "והא", "איכא", "מליקה", "והא", "איכא", "חפינה", "אלא", "זו", "היא", "מעבודות", "קשות", "שבמקדש"]

abbrev hardest4476 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 5 = ["וזו", "היא", "עבודה", "קשה", "שבמקדש"]) ∧
    (hardest4476 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["אלא", "זו", "היא", "מעבודות", "קשות", "שבמקדש"]) ∧
    (hardest4476 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmongHardestServices
