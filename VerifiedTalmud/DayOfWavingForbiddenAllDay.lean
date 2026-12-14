import VerifiedTalmud.Catalog
/-! 41a:9–11. Lest the Temple be rebuilt and people eat at dawn as the year before, not knowing that without the Temple dawn permitted, while with it only the omer permits. The flags are the Temple rebuilt and the omer offered. Rabban Yoḥanan ben Zakkai followed Rabbi Yehuda, who holds that without the Temple the whole day is forbidden by Torah law. The flags are Rabbi Yehuda’s view and that the Temple stands. -/
namespace Talmud.DayOfWavingForbiddenAllDay
open Catalog

def paragraph9 : List String := ["ושיהא", "יום", "הנף:", "מ\"ט", "מהרה", "יבנה", "בית", "המקדש", "ויאמרו", "אשתקד", "מי", "לא", "אכלנו", "בהאיר", "מזרח", "השתא", "נמי", "ניכול", "ואינהו", "לא", "ידעי", "דאשתקד", "דלא", "הוה", "בית", "המקדש", "האיר", "מזרח", "התיר", "השתא", "דאיכא", "בית", "המקדש", "עומר", "מתיר"]
def paragraph10 : List String := ["דאיבני", "אימת", "אילימא", "דאיבני", "בשיתסר", "הרי", "התיר", "האיר", "מזרח", "אלא", "דאיבני", "בחמיסר", "מחצות", "היום", "ולהלן", "תשתרי", "דהא", "תנן", "הרחוקים", "מותרין", "מחצות", "היום", "ולהלן", "לפי", "שאין", "ב\"ד", "מתעצלים", "בו"]
def paragraph11 : List String := ["לא", "צריכא", "דאיבני", "בליליא", "אי", "נמי", "סמוך", "לשקיעת", "החמה", "(אמר)", "רב", "נחמן", "בר", "יצחק", "אמר", "רבן", "יוחנן", "בן", "זכאי", "בשיטת", "ר'", "יהודה", "אמר'", "דאמר", "מן", "התורה", "הוא", "אסור", "דכתיב"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev permittedAtDawn (templeRebuilt omerOffered : Bool) : Bool := !templeRebuilt || omerOffered
abbrev forbiddenAllDay (yehudaView templeStands : Bool) : Bool := yehudaView && !templeStands

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 73).take 5 = ["רב", "נחמן", "בר", "יצחק", "אמר"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 78).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 82).take 3 = ["בשיטת", "ר'", "יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 7 = ["דלא", "הוה", "בית", "המקדש", "האיר", "מזרח", "התיר"]) ∧
    (permittedAtDawn false o = true ∧ permittedAtDawn true false = false ∧ permittedAtDawn true true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 86).take 5 = ["דאמר", "מן", "התורה", "הוא", "אסור"]) ∧
    (forbiddenAllDay true false = true ∧ forbiddenAllDay false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DayOfWavingForbiddenAllDay
