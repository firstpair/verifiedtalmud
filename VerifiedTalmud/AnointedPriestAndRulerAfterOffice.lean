import VerifiedTalmud.Catalog
/-! 10a:1–4. Fix an inadvertent act after retirement. Test the special offering only. Compare the former ruler with the former anointed priest. Ordinary offerings are outside the model. -/
namespace Talmud.AnointedPriestAndRulerAfterOffice
open Catalog

def paragraph1 : List String := ["ואח\"כ", "חטא", "מביא", "פר", "חטא", "ואח\"כ", "עבר", "ממשיחותו", "צריכא", "למימר", "משום", "דקתני", "גבי", "נשיא", "דכי", "עבר", "מנשיאותו", "ואח\"כ", "חטא", "כהדיוט", "מייתי", "אהכי", "תני", "גבי", "משיח", "[חטא", "ואח\"כ", "עבר]", "מביא", "פר"]
def paragraph2 : List String := ["מנא", "ה\"מ", "דתנו", "רבנן", "(ויקרא", "ד,", "ג)", "והקריב", "על", "חטאתו", "מלמד", "שמביא", "חטאתו", "משעבר"]
def paragraph3 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "נשיא", "שמביא", "בשגגת", "מעשה", "אין", "מביא", "חטאתו", "משעבר", "משיח", "שאין", "מביא", "בשגגת", "מעשה", "אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה", "[לא]", "כ\"ש", "תלמוד", "לומר", "והקריב", "על", "חטאתו", "מלמד", "שמביא", "על", "חטאתו", "משעבר"]
def paragraph4 : List String := ["ונייתי", "נמי", "נשיא", "מק\"ו", "ומה", "משיח", "שאין", "מביא", "בשגגת", "מעשה", "מביא", "חטאת", "משעבר", "נשיא", "שמביא", "חטאת", "בשגגת", "מעשה", "אינו", "דין", "שמביא", "חטאתו", "משעבר", "תלמוד", "לומר", "(ויקרא", "ד,", "כב)", "אשר", "נשיא", "יחטא", "כשהוא", "נשיא", "אין", "כשהוא", "הדיוט", "לא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev priestOffering (errorAct errorRuling : Bool) := errorAct && errorRuling
abbrev rulerOffering (errorAct inOffice : Bool) := errorAct && inOffice

theorem textualCase (r : Bool) :
    ((words.drop 40).take 4 = ["מלמד", "שמביא", "חטאתו", "משעבר"] ∧
     (words.drop 62).take 7 = ["אלא", "על", "העלם", "דבר", "עם", "שגגת", "מעשה"]) ∧
    (priestOffering true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a r : Bool) :
    ((words.drop 109).take 9 = ["אשר", "נשיא", "יחטא", "כשהוא", "נשיא", "אין", "כשהוא", "הדיוט", "לא:"]) ∧
    (priestOffering a r ≠ rulerOffering a false ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.AnointedPriestAndRulerAfterOffice
