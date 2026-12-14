import VerifiedTalmud.Catalog
/-! 17a:4–6. The flags mark the Sages needing his learning and Heaven’s name being desecrated if he is left alone. Both pull at once. The flags mark a teacher resembling an angel of the Lord and his knowing Torah. Knowledge without the first is not enough, so Rav Yehuda excommunicated the man. -/
namespace Talmud.AngelLikeTeacher
open Catalog

def paragraph4 : List String := ["ההוא", "צורבא", "מרבנן", "דהוו", "סנו", "שומעניה", "א\"ר", "יהודה", "היכי", "ליעביד", "לשמתיה", "צריכי", "ליה", "רבנן", "לא", "לשמתיה", "קא", "מיתחיל", "שמא", "דשמיא"]
def paragraph5 : List String := ["א\"ל", "לרבב\"ח", "מידי", "שמיע", "לך", "בהא", "א\"ל", "הכי", "א\"ר", "יוחנן", "מאי", "דכתיב", "(מלאכי", "ב,", "ז)", "כי", "שפתי", "כהן", "ישמרו", "דעת", "ותורה", "יבקשו", "מפיהו", "כי", "מלאך", "ה'", "צבאות", "הוא", "אם", "דומה", "הרב", "למלאך", "ה'", "יבקשו", "תורה", "מפיו", "ואם", "לאו", "אל", "יבקשו", "תורה", "מפיו"]
def paragraph6 : List String := ["שמתיה", "רב", "יהודה", "לסוף", "איחלש", "רב", "יהודה", "אתו", "רבנן", "לשיולי", "ביה", "ואתא", "איהו", "נמי", "בהדייהו", "כד", "חזייה", "רב", "יהודה", "חייך"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev dilemma (rabbisNeedHim nameDesecrated : Bool) := rabbisNeedHim && nameDesecrated
abbrev seekTorahFrom (resemblesAngel learned : Bool) := resemblesAngel && learned

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 62).take 3 = ["שמתיה", "רב", "יהודה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 21).take 2 = ["לרבב\"ח", "מידי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 3 = ["יוחנן", "מאי", "דכתיב"]) else
  false

theorem textualCase (n d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 10 = ["לשמתיה", "צריכי", "ליה", "רבנן", "לא", "לשמתיה", "קא", "מיתחיל", "שמא", "דשמיא"]) ∧
    (dilemma n d = true ↔ n = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases d <;> decide

theorem consequence (a l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 14 = ["אם", "דומה", "הרב", "למלאך", "ה'", "יבקשו", "תורה", "מפיו", "ואם", "לאו", "אל", "יבקשו", "תורה", "מפיו"]) ∧
    (seekTorahFrom false l = false ∧ (seekTorahFrom a true = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

end Talmud.AngelLikeTeacher
