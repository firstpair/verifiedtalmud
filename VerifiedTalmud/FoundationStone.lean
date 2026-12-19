import VerifiedTalmud.Catalog
/-! 26b:5. From the first prophets. Shetiyya. -/
namespace Talmud.FoundationStone
open Catalog

def words : List String := ["ולמ\"ד", "בית", "המקדש", "נמי", "דתנן", "אבן", "היתה", "שם", "מימות", "נביאים", "הראשונים", "ושתייה", "היתה", "נקראת"]

abbrev name3565 : String := "Shetiyya"

theorem textualCase  :
    ((words.drop 5).take 6 = ["אבן", "היתה", "שם", "מימות", "נביאים", "הראשונים"]) ∧
    (name3565 = "Shetiyya") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["ושתייה", "היתה", "נקראת"]) ∧
    (name3565 = "Shetiyya") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundationStone
