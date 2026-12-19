import VerifiedTalmud.Catalog
/-! 33a:3. Except. Asked. -/
namespace Talmud.NicanorGateLeper
open Catalog

def words : List String := ["חוץ", "מזו", "שהיתה", "בשער", "נקנור", "שאין", "מצורע", "יכול", "ליכנס", "לשם", "עד", "שמזין", "עליו", "מדם", "חטאתו", "ומדם", "אשמו", "ואי", "אמרת", "ביאה", "במקצת", "לא", "שמה", "ביאה", "ליעייל", "ידיה", "ולסמוך"]

abbrev enters5125 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["חוץ", "מזו", "שהיתה", "בשער", "נקנור"]) ∧
    (enters5125 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 3 = ["ליעייל", "ידיה", "ולסמוך"]) ∧
    (enters5125 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NicanorGateLeper
