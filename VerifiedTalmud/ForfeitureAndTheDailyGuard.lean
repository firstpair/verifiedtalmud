import VerifiedTalmud.Catalog
/-! 58a:8–10. Group weekly and longer engagements together as bundled pay. Assume failure to guard. Under the proposed interpretation, the daily guard has no Shabbat wages to forfeit regardless of performance. Leave the final liability rule open. -/
namespace Talmud.ForfeitureAndTheDailyGuard
open Catalog

def paragraph8 : List String := ["נושא", "שכר", "אינו", "משלם:", "רמי", "ליה", "רב", "יוסף", "בר", "חמא", "לרבה", "תנן", "נושא", "שכר", "אינו", "משלם", "ורמינהי", "השוכר", "את", "הפועל", "לשמור", "את", "הפרה", "לשמור", "את", "התינוק", "לשמור", "את", "הזרעים", "אין", "נותנין", "לו", "שכר", "שבת", "לפיכך", "אין", "אחריות", "שבת", "עליו"]
def paragraph9 : List String := ["היה", "שכיר", "שבת", "שכיר", "חדש", "שכיר", "שנה", "שכיר", "שבוע", "נותנין", "לו", "שכר", "שבת", "לפיכך", "אחריות", "שבת", "עליו", "מאי", "לאו", "לשלם"]
def paragraph10 : List String := ["לא", "להפסיד", "שכרו", "אי", "הכי", "רישא", "דקתני", "אין", "אחריות", "שבת", "עליו", "הכי", "נמי", "דלהפסיד", "שכרו", "ומי", "אית", "ליה", "שכר", "שבת", "והא", "קתני", "אין", "נותנין", "לו", "שכר", "שבת", "אשתיק"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev forfeitable (bundled defaulted : Bool) := bundled && defaulted

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chama» then decide ((words.drop 6).take 4 = ["רב", "יוסף", "בר", "חמא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 1 = ["לרבה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 7 = ["רמי", "ליה", "רב", "יוסף", "בר", "חמא", "לרבה"] ∧
     (words.drop 29).take 5 = ["אין", "נותנין", "לו", "שכר", "שבת"] ∧
     (words.drop 48).take 8 = ["נותנין", "לו", "שכר", "שבת", "לפיכך", "אחריות", "שבת", "עליו"]) ∧
    (forfeitable b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 59).take 3 = ["לא", "להפסיד", "שכרו"] ∧
     (words.drop 74).take 5 = ["ומי", "אית", "ליה", "שכר", "שבת"] ∧
     (words.drop 81).take 6 = ["אין", "נותנין", "לו", "שכר", "שבת", "אשתיק"]) ∧
    (forfeitable false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ForfeitureAndTheDailyGuard
