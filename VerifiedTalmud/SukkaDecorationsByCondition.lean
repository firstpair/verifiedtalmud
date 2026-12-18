import VerifiedTalmud.Catalog
/-! 30b:11. The flag says whether a condition was stipulated. All follows the condition, even for a sukka of mitzva. -/
namespace Talmud.SukkaDecorationsByCondition
open Catalog

def words : List String := ["וסוכה", "דמצוה", "לא", "והתניא", "סככה", "כהלכתה", "ועטרה", "בקרמים", "ובסדינין", "המצויירין", "ותלה", "בה", "אגוזים", "שקדים", "אפרסקים", "ורמונים", "ופרכילי", "ענבים", "יינות", "שמנים", "וסלתות", "ועטרות", "שבלים", "אסור", "להסתפק", "מהן", "עד", "מוצאי", "יום", "טוב", "האחרון", "של", "חג", "ואם", "התנה", "עליהם", "הכל", "לפי", "תנאו"]

abbrev usable2495 (stipulated : Bool) : Bool := stipulated

theorem textualCase  :
    ((words.drop 23).take 10 = ["אסור", "להסתפק", "מהן", "עד", "מוצאי", "יום", "טוב", "האחרון", "של", "חג"]) ∧
    (usable2495 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 6 = ["ואם", "התנה", "עליהם", "הכל", "לפי", "תנאו"]) ∧
    (usable2495 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkaDecorationsByCondition
