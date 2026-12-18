import VerifiedTalmud.Catalog
/-! 40a:1. The flag says whether eaten in a holy place. It is a mitzva in a holy place. -/
namespace Talmud.MatzaInAHolyPlace
open Catalog

def words : List String := ["שבתחלה", "היתה", "עליו", "בכלל", "היתר", "נאסרה", "וחזרה", "והותרה", "יכול", "תחזור", "להיתירה", "הראשון", "ת\"ל", "מצות", "תאכל", "במקום", "קדוש", "מצוה"]

abbrev mitzva2861 (holyPlace : Bool) : Bool := holyPlace

theorem textualCase  :
    ((words.drop 8).take 4 = ["יכול", "תחזור", "להיתירה", "הראשון"]) ∧
    (mitzva2861 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["ת\"ל", "מצות", "תאכל", "במקום", "קדוש", "מצוה"]) ∧
    (mitzva2861 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MatzaInAHolyPlace
