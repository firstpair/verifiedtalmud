import VerifiedTalmud.Catalog
/-! 41a:1. The first flag says the payment is a penalty, the second that he admits it. A penalty is not paid on one’s own admission. Payment that is compensation, not a penalty, is paid on his own admission. -/
namespace Talmud.AdmittingSeductionTheftAndAKilling
open Catalog

def words : List String := ["מתני׳", "האומר", "פתיתי", "את", "בתו", "של", "פלוני", "משלם", "בושת", "ופגם", "על", "פי", "עצמו", "ואין", "משלם", "קנס", "האומר", "גנבתי", "משלם", "את", "הקרן", "על", "פי", "עצמו", "ואין", "משלם", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "המית", "שורי", "את", "פלוני", "או", "שורו", "של", "פלוני", "הרי", "זה", "משלם", "על", "פי", "עצמו", "המית", "שורי", "עבדו", "של", "פלוני", "אין", "משלם", "ע\"פ", "עצמו", "זה", "הכלל", "כל", "המשלם", "יתר", "על", "מה", "שהזיק", "אינו", "משלם", "ע\"פ", "עצמו:"]

abbrev paysOnAdmission (isPenalty admitted : Bool) : Bool := admitted && !isPenalty

theorem textualCase (a : Bool) :
    ((words.drop 24).take 7 = ["ואין", "משלם", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה"]) ∧
    (paysOnAdmission true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 31).take 4 = ["המית", "שורי", "את", "פלוני"]) ∧
    (paysOnAdmission false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AdmittingSeductionTheftAndAKilling
