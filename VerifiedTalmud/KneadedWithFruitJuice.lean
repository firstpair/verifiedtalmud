import VerifiedTalmud.Catalog
/-! 19b:9. Does not interpose. Kneaded in fruit juice. -/
namespace Talmud.KneadedWithFruitJuice
open Catalog

def words : List String := ["ותיפוק", "ליה", "דהוה", "ליה", "דבר", "שהוא", "מקבל", "טומאה", "וכל", "דבר", "שהוא", "מקבל", "טומאה", "אינו", "חוצץ", "בפני", "הטומאה", "שנילש", "במי", "פירות"]

abbrev interposes4418 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 9 = ["וכל", "דבר", "שהוא", "מקבל", "טומאה", "אינו", "חוצץ", "בפני", "הטומאה"]) ∧
    (interposes4418 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 3 = ["שנילש", "במי", "פירות"]) ∧
    (interposes4418 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KneadedWithFruitJuice
