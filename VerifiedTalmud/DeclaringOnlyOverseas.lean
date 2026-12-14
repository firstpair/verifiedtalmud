import VerifiedTalmud.Catalog
/-! 4a:13. The first flag marks bringing a bill from overseas and the second delivering one overseas. The Rabbis require the declaration in either case and no other. By inference the first tanna does not require it of one delivering a bill overseas. -/
namespace Talmud.DeclaringOnlyOverseas
open Catalog

def words : List String := ["תנן", "וחכמים", "אומרים", "אינו", "צריך", "שיאמר", "בפני", "נכתב", "ובפני", "נחתם", "אלא", "המביא", "ממדינת", "הים", "והמוליך", "מכלל", "דתנא", "קמא", "סבר", "מוליך", "לא", "צריך", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "לפי", "שאין", "בקיאין", "לשמה"]

abbrev rabbisDeclare (bringsFromOverseas deliversOverseas : Bool) := bringsFromOverseas || deliversOverseas
abbrev firstTannaDeclare (bringsFromOverseas deliversOverseas : Bool) := bringsFromOverseas

theorem textualCase (b d : Bool) :
    ((words.drop 10).take 5 = ["אלא", "המביא", "ממדינת", "הים", "והמוליך"]) ∧
    (rabbisDeclare b d = true ↔ b = true ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (b d : Bool) :
    ((words.drop 15).take 7 = ["מכלל", "דתנא", "קמא", "סבר", "מוליך", "לא", "צריך"]) ∧
    (firstTannaDeclare false true = false ∧ firstTannaDeclare b d = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.DeclaringOnlyOverseas
