import VerifiedTalmud.Catalog
/-! 56a:2. Patrimony sales. My week, yours. -/
namespace Talmud.PatrimonySales
open Catalog

def words : List String := ["יכול", "אף", "בחובות", "הבאות", "שלא", "מחמת", "הרגל", "ברגל", "ת\"ל", "(דברים", "יח,", "ח)", "לבד", "ממכריו", "על", "האבות", "מה", "מכרו", "האבות", "זה", "לזה", "אני", "בשבתי", "ואתה", "בשבתך:"]

abbrev shift4868 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 4 = ["לבד", "ממכריו", "על", "האבות"]) ∧
    (shift4868 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["אני", "בשבתי", "ואתה", "בשבתך:"]) ∧
    (shift4868 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PatrimonySales
