import VerifiedTalmud.Catalog
/-! 116a:9–10. Rabbi Abbahu’s reply is reported as unsettled. If the two answers cannot both stand, at least one must fail. A true flag denotes the house of Avidan and a false flag the house of Nitzrefei. -/
namespace Talmud.HouseOfAvidanVisits
open Catalog

def paragraph9 : List String := ["א\"ר", "ישמעאל", "ק\"ו", "ומה", "לעשות", "שלום", "בין", "איש", "לאשתו", "אמרה", "תורה", "שמי", "שנכתב", "בקדושה", "ימחה", "על", "המים", "הללו", "שמטילין", "קנאה", "ואיבה", "ותחרות", "בין", "ישראל", "לאביהן", "שבשמים", "על", "אחת", "כמה", "וכמה", "ועליהם", "אמר", "דוד", "(תהלים", "קלט,", "כא)", "הלא", "משנאיך", "ה'", "אשנא", "ובתקוממיך", "אתקוטט", "תכלית", "שנאה", "שנאתים", "לאויבים", "היו", "לי", "וכשם", "שאין", "מצילין", "אותן", "מפני", "הדליקה", "כך", "אין", "מצילין", "אותן", "לא", "מן", "המפולת", "ולא", "מן", "המים", "ולא", "מדבר", "המאבדן"]
def paragraph10 : List String := ["בעי", "מיניה", "יוסף", "בר", "חנין", "מר'", "אבהו", "הני", "ספרי", "דבי", "אבידן", "מצילין", "אותן", "מפני", "הדליקה", "או", "אין", "מצילין", "אין", "ולאו", "ורפיא", "בידיה", "רב", "לא", "אזיל", "לבי", "אבידן", "וכ\"ש", "לבי", "נצרפי", "שמואל", "לבי", "נצרפי", "לא", "אזיל", "לבי", "אבידן", "אזיל", "אמרו", "ליה", "לרבא", "מ\"ט", "לא", "אתית", "לבי", "אבידן", "אמר", "להו", "דיקלא", "פלניא", "איכא", "באורחא", "וקשי", "לי", "ניעקריה", "דוכתיה", "קשי", "לי", "מר", "בר", "יוסף", "אמר", "אנא", "מינייהו", "אנא", "ולא", "מסתפינא", "מינייהו", "זימנא", "חדא", "אזיל", "בעו", "לסכוניה", "[הוספה", "מחסרונות", "הש\"ס:", "רבי", "מאיר", "הוה", "קרי", "ליה", "און", "גליון", "רבי", "יוחנן", "הוה", "קרי", "ליה", "עון", "גליון.]"]

def words : List String := paragraph9 ++ paragraph10
abbrev ravGoes (_avidan : Bool) := false
abbrev shmuelGoes (avidan : Bool) := avidan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 73).take 1 = ["אבהו"]) else
  if p = «rav» then decide ((words.drop 89).take 3 = ["רב", "לא", "אזיל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 97).take 1 = ["שמואל"]) else
  if p = «rava» then decide ((words.drop 107).take 1 = ["לרבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 85).take 4 = ["אין", "ולאו", "ורפיא", "בידיה"]) ∧
    ((a && b) = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 89).take 5 = ["רב", "לא", "אזיל", "לבי", "אבידן"] ∧
     (words.drop 97).take 8 = ["שמואל", "לבי", "נצרפי", "לא", "אזיל", "לבי", "אבידן", "אזיל"]) ∧
    (shmuelGoes a ≠ ravGoes a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HouseOfAvidanVisits
