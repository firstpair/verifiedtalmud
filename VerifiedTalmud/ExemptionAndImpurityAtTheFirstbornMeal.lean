import VerifiedTalmud.Catalog
/-! 33a:6–11. Start with ordinary eligible domestic stock and transfer the wild animals’ exemption to disqualified consecrated animals. Other grounds of exemption are held absent. In the Paschal case brought in impurity both schools bar the listed bodily impurities. For firstborn meat only Beit Shammai applies that distinction to the blemished animal. -/
namespace Talmud.ExemptionAndImpurityAtTheFirstbornMeal
open Catalog

def paragraph6 : List String := ["ואידך", "מה", "צבי", "ואיל", "פטורים", "מן", "הבכורה", "אף", "פסולי", "המוקדשין", "פטורין", "מן", "הבכורה"]
def paragraph7 : List String := ["ת\"ר", "בכור", "אין", "מאכילין", "אותו", "לנדות", "דברי", "בית", "שמאי", "וב\"ה", "אומרים", "מאכילין", "אותו", "לנדות", "מ\"ט", "דב\"ש", "דכתיב", "(במדבר", "יח,", "יח)", "ובשרם", "יהיה", "לך", "מה", "התם", "נדות", "לא", "אף", "הכא", "נדות", "לא"]
def paragraph8 : List String := ["וב\"ה", "הני", "מילי", "תם", "אבל", "בעל", "מום", "הטמא", "והטהור", "אכלה"]
def paragraph9 : List String := ["וב\"ש", "ה\"מ", "היכא", "דאין", "טומאה", "יוצאה", "עליו", "מגופו", "אבל", "היכא", "דטומאה", "יוצאה", "עליו", "מגופו", "לא"]
def paragraph10 : List String := ["דאשכחן", "דפליג", "רחמנא", "בין", "טומאה", "יוצאה", "עליו", "מגופו", "לבין", "שאין", "טומאה", "יוצאה", "עליו", "מגופו", "דתנן", "הפסח", "שבא", "בטומאה", "לא", "יאכלו", "ממנו", "זבים", "ומצורעין", "וזבות", "ונדות", "ויולדות"]
def paragraph11 : List String := ["וב\"ה", "התם", "הוא", "דגלי", "רחמנא", "(במדבר", "ט", "י)", "טמא", "נפש", "אבל", "הכא", "טמא", "סתמא", "כתיב", "לא", "שנא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def firstbornDuty (domestic disqualified : Bool) := domestic && !disqualified
def barred (hillel paschal blemished bodily : Bool) :=
  if paschal then bodily else !blemished || (!hillel && bodily)

theorem textualCase (disqualified : Bool) :
    ((words.drop 1).take 12 = ["מה", "צבי", "ואיל", "פטורים", "מן", "הבכורה", "אף", "פסולי", "המוקדשין", "פטורין", "מן", "הבכורה"]) ∧
    (firstbornDuty true disqualified = firstbornDuty false false ↔ disqualified = true) := by
  refine ⟨by decide, ?_⟩
  cases disqualified <;> decide

theorem consequence (pesach blemish internal : Bool) :
    ((words.drop 14).take 8 = ["בכור", "אין", "מאכילין", "אותו", "לנדות", "דברי", "בית", "שמאי"] ∧
     (words.drop 48).take 6 = ["אבל", "בעל", "מום", "הטמא", "והטהור", "אכלה"] ∧
     (words.drop 63).take 6 = ["היכא", "דטומאה", "יוצאה", "עליו", "מגופו", "לא"] ∧
     (words.drop 84).take 3 = ["הפסח", "שבא", "בטומאה"] ∧
     (words.drop 105).take 7 = ["אבל", "הכא", "טמא", "סתמא", "כתיב", "לא", "שנא"]) ∧
    (barred false pesach blemish internal ≠ barred true pesach blemish internal ↔ pesach = false ∧ blemish = true ∧ internal = true) := by
  refine ⟨by decide, ?_⟩
  cases pesach <;> cases blemish <;> cases internal <;> decide

end Talmud.ExemptionAndImpurityAtTheFirstbornMeal
