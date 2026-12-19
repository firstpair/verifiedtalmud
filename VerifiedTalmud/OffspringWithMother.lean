import VerifiedTalmud.Catalog
/-! 114b:1. Forbidden. Mother’s milk. -/
namespace Talmud.OffspringWithMother
open Catalog

def words : List String := ["היא", "עצמה", "בחלבה", "מנין", "אמרת", "ק\"ו", "ומה", "במקום", "שלא", "נאסר", "פרי", "עם", "פרי", "בשחיטה", "נאסר", "פרי", "עם", "האם", "בשחיטה", "מקום", "שנאסר", "פרי", "עם", "פרי", "בבשול", "אינו", "דין", "שנאסר", "פרי", "עם", "האם", "בבשול", "ת\"ל", "בחלב", "אמו"]

abbrev forbidden5276 : Bool := true

theorem textualCase  :
    ((words.drop 25).take 7 = ["אינו", "דין", "שנאסר", "פרי", "עם", "האם", "בבשול"]) ∧
    (forbidden5276 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 3 = ["ת\"ל", "בחלב", "אמו"]) ∧
    (forbidden5276 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OffspringWithMother
