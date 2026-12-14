import VerifiedTalmud.Catalog
/-! 11a:10–11. The flags record the approach of dark and the needle he carries. He might forget and go out with it. Standing in one domain and drinking in the other is barred. It is allowed once his head and most of his body are where he drinks. -/
namespace Talmud.TailorNeedleAndDrinking
open Catalog

def paragraph10 : List String := ["מתני׳", "לא", "יצא", "החייט", "במחטו", "סמוך", "לחשכה", "שמא", "ישכח", "ויצא", "ולא", "הלבלר", "בקולמוסו", "ולא", "יפלה", "את", "כליו", "ולא", "יקרא", "לאור", "הנר", "באמת", "אמרו", "החזן", "רואה", "היכן", "תינוקות", "קוראין", "אבל", "הוא", "לא", "יקרא", "כיוצא", "בו", "לא", "יאכל", "הזב", "עם", "הזבה", "מפני", "הרגל", "עבירה:"]
def paragraph11 : List String := ["גמ׳", "תנן", "התם", "לא", "יעמוד", "אדם", "ברה\"י", "וישתה", "ברה\"ר", "בר\"ה", "וישתה", "ברה\"י", "אבל", "אם", "הכניס", "ראשו", "ורובו", "למקום", "שהוא", "שותה", "מותר"]

def words : List String := paragraph10 ++ paragraph11
abbrev barred (nearDark carriesTool : Bool) := nearDark && carriesTool
abbrev mayDrink (otherDomain headAndMostIn : Bool) := !otherDomain || headAndMostIn

theorem textualCase (d t : Bool) :
    ((words.drop 1).take 9 = ["לא", "יצא", "החייט", "במחטו", "סמוך", "לחשכה", "שמא", "ישכח", "ויצא"]) ∧
    (barred d t = true ↔ d = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

theorem consequence (o h : Bool) :
    ((words.drop 54).take 9 = ["אבל", "אם", "הכניס", "ראשו", "ורובו", "למקום", "שהוא", "שותה", "מותר"]) ∧
    (mayDrink o h = false ↔ o = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases h <;> decide

end Talmud.TailorNeedleAndDrinking
