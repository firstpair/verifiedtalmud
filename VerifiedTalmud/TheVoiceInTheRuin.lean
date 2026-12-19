import VerifiedTalmud.Catalog
/-! 3a:14. Count the recurring lament as reported, for whole days only. Even one full day exceeds the one occasion the narrator heard. Mark occasions of the reported response joining praise and grief. Either venue can supply the setting, with the congregational answer required in both. These occasions have no stated daily count. -/
namespace Talmud.TheVoiceInTheRuin
open Catalog

def words : List String := ["ואמר", "לי", "בני", "מה", "קול", "שמעת", "בחורבה", "זו", "ואמרתי", "לו", "שמעתי", "בת", "קול", "שמנהמת", "כיונה", "ואומרת", "אוי", "לבנים", "שבעונותיהם", "החרבתי", "את", "ביתי", "ושרפתי", "את", "היכלי", "והגליתים", "לבין", "האומות", "ואמר", "לי", "חייך", "וחיי", "ראשך", "לא", "שעה", "זו", "בלבד", "אומרת", "כך", "אלא", "בכל", "יום", "ויום", "שלש", "פעמים", "אומרת", "כך", "ולא", "זו", "בלבד", "אלא", "בשעה", "שישראל", "נכנסין", "לבתי", "כנסיות", "ולבתי", "מדרשות", "ועונין", "יהא", "שמיה", "הגדול", "מבורך", "הקדוש", "ברוך", "הוא", "מנענע", "ראשו", "ואומר", "אשרי", "המלך", "שמקלסין", "אותו", "בביתו", "כך", "מה", "לו", "לאב", "שהגלה", "את", "בניו", "ואוי", "להם", "לבנים", "שגלו", "מעל", "שולחן", "אביהם:"]

def context3ap12 : List String := ["תניא", "אמר", "רבי", "יוסי", "פעם", "אחת", "הייתי", "מהלך", "בדרך", "ונכנסתי", "לחורבה", "אחת", "מחורבות", "ירושלים", "להתפלל", "בא", "אליהו", "זכור", "לטוב", "ושמר", "לי", "על", "הפתח", "(והמתין", "לי)", "עד", "שסיימתי", "תפלתי", "לאחר", "שסיימתי", "תפלתי", "אמר", "לי", "שלום", "עליך", "רבי", "ואמרתי", "לו", "שלום", "עליך", "רבי", "ומורי", "ואמר", "לי", "בני", "מפני", "מה", "נכנסת", "לחורבה", "זו", "אמרתי", "לו", "להתפלל", "ואמר", "לי", "היה", "לך", "להתפלל", "בדרך", "ואמרתי", "לו", "מתיירא", "הייתי", "שמא", "יפסיקו", "בי", "עוברי", "דרכים", "ואמר", "לי", "היה", "לך", "להתפלל", "תפלה", "קצרה"]
def laments (days : Nat) := 3 * days
def response (studyHouse synagogue answer : Bool) := (studyHouse || synagogue) && answer
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context3ap12.drop 1).take 3 = ["אמר", "רבי", "יוסי"]) else
  if p = «elijah» then decide ((context3ap12.drop 15).take 4 = ["בא", "אליהו", "זכור", "לטוב"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 10).take 5 = ["שמעתי", "בת", "קול", "שמנהמת", "כיונה"] ∧
     (words.drop 33).take 14 = ["לא", "שעה", "זו", "בלבד", "אומרת", "כך", "אלא", "בכל", "יום", "ויום", "שלש", "פעמים", "אומרת", "כך"]) ∧
    (0 < d → 1 < laments d ∧ laments (d+1) = laments d + 3) := by
  refine ⟨by decide, ?_⟩
  unfold laments
  omega

theorem consequence (hall house reply : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 51).take 12 = ["בשעה", "שישראל", "נכנסין", "לבתי", "כנסיות", "ולבתי", "מדרשות", "ועונין", "יהא", "שמיה", "הגדול", "מבורך"] ∧
     (words.drop 69).take 6 = ["אשרי", "המלך", "שמקלסין", "אותו", "בביתו", "כך"] ∧
     (words.drop 81).take 7 = ["ואוי", "להם", "לבנים", "שגלו", "מעל", "שולחן", "אביהם:"]) ∧
    (response hall house reply = response house hall reply ∧ (response hall house true ≠ response hall house false ↔ hall = true ∨ house = true)) := by
  refine ⟨by decide, ?_⟩
  cases hall <;> cases house <;> cases reply <;> decide

end Talmud.TheVoiceInTheRuin
