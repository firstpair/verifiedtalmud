import VerifiedTalmud.Catalog
/-! 84a:8–17. The lists classify the two relationships independently. Compare a husband-side secondary prohibition with a listed biblical prohibition producing the same husband-side bar. With the other brother fixed, the permission pair can be identical despite different rights to the settlement. For the ordinary priest brother track only acquired ḥalala status from a High Priest’s union with a widow or a ḥalal’s union with an eligible woman. The following discussion tests the choice of widow too. Mere betrothal effects neither change. -/
namespace Talmud.PermissionToEachBrother
open Catalog

def paragraph8 : List String := ["ואלו", "מותרות", "ליבמיהן", "ואסורות", "לבעליהן", "כ\"ג", "שקידש", "את", "האלמנה", "ויש", "לו", "אח", "כהן", "הדיוט", "כשר", "שנשא", "חללה", "ויש", "לו", "אח", "חלל", "ישראל", "שנשא", "ממזרת", "ויש", "לו", "אח", "ממזר", "ממזר", "שנשא", "בת", "ישראל", "ויש", "לו", "אח", "ישראל", "מותרות", "ליבמיהן", "ואסורות", "לבעליהן"]
def paragraph9 : List String := ["ואלו", "אסורות", "לאלו", "ולאלו", "כהן", "גדול", "שנשא", "את", "האלמנה", "ויש", "לו", "אח", "כהן", "גדול", "או", "כהן", "הדיוט", "כשר", "שנשא", "חללה", "ויש", "לו", "אח", "כשר", "ישראל", "שנשא", "ממזרת", "ויש", "לו", "אח", "ישראל", "ממזר", "שנשא", "בת", "ישראל", "ויש", "לו", "אח", "ממזר", "אסורות", "לאלו", "ולאלו", "ושאר", "כל", "הנשים", "מותרות", "לבעליהן", "וליבמיהן"]
def paragraph10 : List String := ["שניות", "מד\"ס", "שנייה", "לבעל", "ולא", "שנייה", "ליבם", "אסורה", "לבעל", "ומותרת", "ליבם", "שנייה", "ליבם", "ולא", "שנייה", "לבעל", "אסורה", "ליבם", "ומותרת", "לבעל", "שנייה", "לזה", "ולזה", "אסורה", "לזה", "ולזה"]
def paragraph11 : List String := ["אין", "לה", "לא", "כתובה", "ולא", "פירות", "ולא", "מזונות", "ולא", "בלאות", "והולד", "כשר", "וכופין", "אותו", "להוציא"]
def paragraph12 : List String := ["אלמנה", "לכ\"ג", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לנתין", "ולממזר", "יש", "להן", "כתובה:"]
def paragraph13 : List String := ["גמ׳", "מאי", "איריא", "דתני", "נשא", "ליתני", "קידש"]
def paragraph14 : List String := ["וכ\"ת", "טעמא", "דנשא", "דהוה", "ליה", "עשה", "ולא", "תעשה", "אבל", "קידש", "אתי", "עשה", "ודוחה", "לא", "תעשה", "והא", "כולה", "פירקין", "עשה", "ולא", "תעשה", "הוא", "ולא", "אתי", "עשה", "ודחי", "לא", "תעשה"]
def paragraph15 : List String := ["משום", "דקבעי", "למיתני", "סיפא", "כ\"ג", "שנשא", "את", "האלמנה", "דוקא", "נשא", "דשוייה", "חללה", "אבל", "קידש", "שריא", "ליה", "תנא", "נמי", "רישא", "נשא"]
def paragraph16 : List String := ["ואדתני", "משום", "סיפא", "ליתני", "משום", "מציעתא", "כ\"ג", "שקידש", "את", "האלמנה", "ויש", "לו", "אח", "כהן", "הדיוט", "אלא", "משום", "בת", "בוקתא", "דקבעי", "למיתני", "חלל", "שנשא", "כשרה", "טעמא", "דנשא", "דשוייה", "חללה", "אבל", "קידש", "שריא", "ליה", "משום", "הכי", "קתני", "נשא"]
def paragraph17 : List String := ["ומאי", "איריא", "דקתני", "אלמנה", "ליתני", "בתולה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context84bp1 : List String := ["וכי", "תימא", "קסבר", "האי", "תנא", "נישואין", "הראשונים", "מפילין", "הרי", "חלל", "שנשא", "כשרה", "ולא", "אמרינן", "נישואין", "הראשונים", "מפילין"]
def context84bp2 : List String := ["הא", "ודאי", "משום", "סיפא", "משום", "דקבעי", "למיתנא", "סיפא", "כ\"ג", "שנשא", "את", "האלמנה", "יש", "לו", "אח", "כ\"ג", "או", "כהן", "הדיוט", "דוקא", "אלמנה", "אבל", "בתולה", "חזיא", "ליה", "משום", "הכי", "קתני", "אלמנה"]
def permissions (barFirst barOther : Bool) := (!barFirst, !barOther)
def contract (listedBiblical secondary : Bool) := listedBiblical && !secondary
def barredToPriest (wasWidow consummated priestDisqualified : Bool) :=
  consummated && (wasWidow || priestDisqualified)

theorem textualCase (first other : Bool) :
    ((words.drop 1).take 4 = ["מותרות", "ליבמיהן", "ואסורות", "לבעליהן"] ∧
     (words.drop 40).take 4 = ["ואלו", "אסורות", "לאלו", "ולאלו"] ∧
     (words.drop 82).take 6 = ["ושאר", "כל", "הנשים", "מותרות", "לבעליהן", "וליבמיהן"] ∧
     (words.drop 90).take 5 = ["שנייה", "לבעל", "ולא", "שנייה", "ליבם"] ∧
     (words.drop 114).take 4 = ["אין", "לה", "לא", "כתובה"] ∧
     (words.drop 124).take 2 = ["והולד", "כשר"] ∧
     (words.drop 142).take 3 = ["יש", "להן", "כתובה:"]) ∧
    (permissions true other = (false,!other) ∧ contract false true ≠ contract true false ∧ (permissions first other = (true,true) ↔ first = false ∧ other = false)) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases other <;> decide

theorem consequence (widow halal : Bool) :
    ((words.drop 146).take 6 = ["מאי", "איריא", "דתני", "נשא", "ליתני", "קידש"] ∧
     (words.drop 157).take 3 = ["עשה", "ולא", "תעשה"] ∧
     (words.drop 188).take 8 = ["דוקא", "נשא", "דשוייה", "חללה", "אבל", "קידש", "שריא", "ליה"] ∧
     (words.drop 221).take 3 = ["חלל", "שנשא", "כשרה"] ∧
     (words.drop 236).take 6 = ["ומאי", "איריא", "דקתני", "אלמנה", "ליתני", "בתולה"]) ∧
    (((context84bp1.drop 0).take 8 = ["וכי", "תימא", "קסבר", "האי", "תנא", "נישואין", "הראשונים", "מפילין"] ∧ (context84bp2.drop 19).take 6 = ["דוקא", "אלמנה", "אבל", "בתולה", "חזיא", "ליה"]) ∧ (barredToPriest widow true halal ≠ barredToPriest widow false halal ↔ widow = true ∨ halal = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases widow <;> cases halal <;> decide

end Talmud.PermissionToEachBrother
