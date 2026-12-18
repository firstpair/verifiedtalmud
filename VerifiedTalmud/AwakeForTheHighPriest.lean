import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 19b:14–16. They too stayed awake in memory of the Temple, but they sinned. -/
namespace Talmud.AwakeForTheHighPriest
open Catalog

def paragraph14 : List String := ["ומעסיקין", "אותו", "עד", "שיגיע", "זמן", "שחיטה", "(וכו')", "תנא", "לא", "היו", "מעסיקין", "אותו", "לא", "בנבל", "ולא", "בכנור", "אלא", "בפה", "ומה", "היו", "אומרין", "(תהלים", "קכז,", "א)", "אם", "ה'", "לא", "יבנה", "בית", "שוא", "עמלו", "בוניו", "בו"]
def paragraph15 : List String := ["מיקירי", "ירושלים", "לא", "היו", "ישנין", "כל", "הלילה", "כדי", "שישמע", "כ\"ג", "קול", "הברה", "ולא", "תהא", "שינה", "חוטפתו", "תניא", "אבא", "שאול", "אמר", "אף", "בגבולין", "היו", "עושין", "כן", "זכר", "למקדש", "אלא", "שהיו", "חוטאין"]
def paragraph16 : List String := ["אמר", "אביי", "ואיתימא", "ר\"נ", "בר", "יצחק", "תרגומא", "נהרדעא", "דא\"ל", "אליהו", "לרב", "יהודה", "אחוה", "דרב", "סלא", "חסידא", "אמריתו", "אמאי", "לא", "אתי", "משיח", "והא", "האידנא", "יומא", "דכיפורי", "הוא", "ואבעול", "כמה", "בתולתא", "בנהרדעא", "אמר", "ליה", "הקב\"ה", "מאי", "אמר", "אמר", "ליה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev worthy (stayedAwake sinned : Bool) := stayedAwake && !sinned
abbrev delayed (dayOfAtonement sinInTheCity : Bool) := dayOfAtonement && sinInTheCity

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 50).take 3 = ["אבא", "שאול", "אמר"]) else
  if p = «abaye» then decide ((words.drop 63).take 3 = ["אמר", "אביי", "ואיתימא"]) else
  if p = «elijah» then decide ((words.drop 72).take 3 = ["אליהו", "לרב", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((paragraph16.drop 3).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  if p = «rav-yehudah-brother-of-rav-salla-hasida» then decide ((paragraph16.drop 10).take 6 = ["לרב", "יהודה", "אחוה", "דרב", "סלא", "חסידא"]) else
  false

theorem textualCase (a s : Bool) :
    (participant «rav-nahman-b-yitzhak» = true ∧
     participant «rav-yehudah-brother-of-rav-salla-hasida» = true) ∧
    ((inPassage «abba-shaul» = true ∧
     inPassage «abaye» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 53).take 10 = ["אף", "בגבולין", "היו", "עושין", "כן", "זכר", "למקדש", "אלא", "שהיו", "חוטאין"]) ∧
    (worthy a s = true ↔ a = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (d s : Bool) :
    (participant «rav-nahman-b-yitzhak» = true ∧
     participant «rav-yehudah-brother-of-rav-salla-hasida» = true) ∧
    ((inPassage «abba-shaul» = true ∧
     inPassage «abaye» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 80).take 4 = ["אמאי", "לא", "אתי", "משיח"]) ∧
    (delayed d s = true ↔ d = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.AwakeForTheHighPriest
