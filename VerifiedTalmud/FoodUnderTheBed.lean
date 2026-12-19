import VerifiedTalmud.Catalog
/-! 112a:2. An evil spirit. His blood is on his head. -/
namespace Talmud.FoodUnderTheBed
open Catalog

def words : List String := ["תנא", "אוכלין", "ומשקין", "תחת", "המטה", "אפילו", "מחופין", "בכלי", "ברזל", "רוח", "רעה", "שורה", "עליהן", "ת\"ר", "לא", "ישתה", "אדם", "מים", "לא", "בלילי", "רביעיות", "ולא", "בלילי", "שבתות", "ואם", "שתה", "דמו", "בראשו", "מפני", "סכנה", "מאי", "סכנה", "רוח", "רעה"]

abbrev danger3751 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["תנא", "אוכלין", "ומשקין", "תחת", "המטה"]) ∧
    (danger3751 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["ואם", "שתה", "דמו", "בראשו", "מפני", "סכנה"]) ∧
    (danger3751 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoodUnderTheBed
