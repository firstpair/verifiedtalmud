import VerifiedTalmud.Catalog
/-! 2b:11–12, 2b:17. Model Rav Ashi’s reading, supported by Ravina, for complete movement between these domains. The broader expression is symmetric. The narrow one loses exactly the inward direction. Count both participants initially, then remove the passive party only in the first group. Four complete and four divided transfers take sixteen to twelve. -/
namespace Talmud.CountingTheParticipantsInCarrying
open Catalog

def paragraph11 : List String := ["ממאי", "מדתנן", "המוציא", "מרשות", "לרשות", "חייב", "מי", "לא", "עסקינן", "דקא", "מעייל", "מרה\"ר", "לרה\"י", "וקא", "קרי", "לה", "הוצאה"]
def paragraph12 : List String := ["וטעמא", "מאי", "כל", "עקירת", "חפץ", "ממקומו", "תנא", "הוצאה", "קרי", "לה"]
def paragraph17 : List String := ["א\"ל", "הא", "לא", "קשיא", "בשלמא"]
def context2bp10 : List String := ["והא", "יציאות", "קתני", "אמר", "רב", "אשי", "תנא", "הכנסה", "נמי", "הוצאה", "קרי", "לה"]
def context2bp13 : List String := ["אמר", "רבינא", "מתניתין", "נמי", "דיקא", "דקתני", "יציאות", "וקא", "מפרש", "הכנסה", "לאלתר", "ש\"מ"]
def context2bp15 : List String := ["א\"ל", "רב", "מתנה", "לאביי", "הא", "תמני", "הויין", "תרתי", "סרי", "הויין"]
def context2bp16 : List String := ["וליטעמיך", "שיתסרי", "הויין"]
def context3ap1 : List String := ["בבא", "דרישא", "פטור", "ומותר", "לא", "קתני", "אלא", "בבא", "דסיפא", "דפטור", "אבל", "אסור", "קשיא"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph17

def transfer (startInside finishInside : Bool) := startInside != finishInside
def participants (whole splitCases : Nat) := whole + 2*splitCases

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context2bp10.drop 3).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «ravina-(i)» then decide ((context2bp13.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «rav-matenah» then decide ((context2bp15.drop 1).take 2 = ["רב", "מתנה"]) else
  if p = «abaye» then decide ((context2bp15.drop 3).take 1 = ["לאביי"]) else
  false

theorem directions (i j : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 9).take 8 = ["דקא", "מעייל", "מרה\"ר", "לרה\"י", "וקא", "קרי", "לה", "הוצאה"] ∧
     (words.drop 19).take 8 = ["כל", "עקירת", "חפץ", "ממקומו", "תנא", "הוצאה", "קרי", "לה"]) ∧
    (transfer i j = transfer j i ∧ (transfer i j ≠ (i && !j) ↔ i = false ∧ j = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases j <;> decide

theorem passiveSide (a b : Nat) :
    (inPassage «rav-matenah» = true ∧
     inPassage «abaye» = true ∧
     (context2bp16.drop 0).take 3 = ["וליטעמיך", "שיתסרי", "הויין"] ∧
     (context3ap1.drop 0).take 6 = ["בבא", "דרישא", "פטור", "ומותר", "לא", "קתני"] ∧
     (words.drop 27).take 5 = ["א\"ל", "הא", "לא", "קשיא", "בשלמא"]) ∧
    (2*(a+b) - participants a b = a ∧ participants 4 4 = 12) := by
  refine ⟨by decide, ?_⟩
  unfold participants
  omega

end Talmud.CountingTheParticipantsInCarrying
