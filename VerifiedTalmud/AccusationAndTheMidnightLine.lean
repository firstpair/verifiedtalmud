import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20a:1–3. Abaye or Rav Naḥman bar Yitzḥak introduces the exchange of Elijah and Rav Yehuda. In Rami bar Ḥama’s homily add the five letter values of השטן and count Yom Kippur as the one exception in a schematic 365-day year. For removing ashes distinguish the vicinity of the call, midnight and the first watch. For limbs that sprang off the altar, compare strictly before and strictly after midnight. The pair records return and liability for misuse. -/
namespace Talmud.AccusationAndTheMidnightLine
open Catalog

def paragraph1 : List String := ["(בראשית", "ד,", "ז)", "לפתח", "חטאת", "רובץ", "ושטן", "מאי", "אמר", "א\"ל", "שטן", "ביומא", "דכיפורי", "לית", "ליה", "רשותא", "לאסטוני", "ממאי", "אמר", "רמי", "בר", "חמא", "השטן", "בגמטריא", "תלת", "מאה", "ושיתין", "וארבעה", "הוי", "תלת", "מאה", "ושיתין", "וארבעה", "יומי", "אית", "ליה", "רשותא", "לאסטוני", "ביומא", "דכיפורי", "לית", "ליה", "רשותא", "לאסטוני"]
def paragraph2 : List String := ["מתני׳", "בכל", "יום", "תורמין", "את", "המזבח", "בקריאת", "הגבר", "או", "סמוך", "לו", "בין", "לפניו", "בין", "לאחריו", "וביוה\"כ", "מחצות", "וברגלים", "מאשמורה", "הראשונה", "ולא", "היתה", "קריאת", "הגבר", "מגעת", "עד", "שהיתה", "עזרה", "מלאה", "מישראל"]
def paragraph3 : List String := ["גמ׳", "תנן", "התם", "אברים", "שפקעו", "מעל", "גבי", "המזבח", "קודם", "חצות", "יחזיר", "ומועלין", "בהן", "לאחר", "חצות", "לא", "יחזיר", "ואין", "מועלין", "בהן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context19bp16 : List String := ["אמר", "אביי", "ואיתימא", "ר\"נ", "בר", "יצחק", "תרגומא", "נהרדעא", "דא\"ל", "אליהו", "לרב", "יהודה", "אחוה", "דרב", "סלא", "חסידא", "אמריתו", "אמאי", "לא", "אתי", "משיח", "והא", "האידנא", "יומא", "דכיפורי", "הוא", "ואבעול", "כמה", "בתולתא", "בנהרדעא", "אמר", "ליה", "הקב\"ה", "מאי", "אמר", "אמר", "ליה"]
def context20ap1 : List String := ["(בראשית", "ד,", "ז)", "לפתח", "חטאת", "רובץ", "ושטן", "מאי", "אמר", "א\"ל", "שטן", "ביומא", "דכיפורי", "לית", "ליה", "רשותא", "לאסטוני", "ממאי", "אמר", "רמי", "בר", "חמא", "השטן", "בגמטריא", "תלת", "מאה", "ושיתין", "וארבעה", "הוי", "תלת", "מאה", "ושיתין", "וארבעה", "יומי", "אית", "ליה", "רשותא", "לאסטוני", "ביומא", "דכיפורי", "לית", "ליה", "רשותא", "לאסטוני"]
inductive Day where
  | ordinary | atonement | festival
  deriving DecidableEq
inductive Time where
  | firstWatch | midnight | nearCall
  deriving DecidableEq
def start : Day → Time
  | .ordinary => .nearCall
  | .atonement => .midnight
  | .festival => .firstWatch
def limbs (before : Bool) := (before, before)
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context19bp16.drop 1).take 1 = ["אביי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context19bp16.drop 3).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  if p = «elijah» then decide ((context19bp16.drop 9).take 1 = ["אליהו"]) else
  if p = «rav-yehudah-brother-of-rav-salla-hasida» then decide ((context19bp16.drop 10).take 6 = ["לרב", "יהודה", "אחוה", "דרב", "סלא", "חסידא"]) else
  if p = «satan» then decide ((context20ap1.drop 10).take 1 = ["שטן"]) else
  if p = «rami-b-hama» then decide ((context20ap1.drop 19).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «elijah» = true ∧
     inPassage «rav-yehudah-brother-of-rav-salla-hasida» = true ∧
     inPassage «satan» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 22).take 7 = ["השטן", "בגמטריא", "תלת", "מאה", "ושיתין", "וארבעה", "הוי"] ∧
     (words.drop 38).take 6 = ["ביומא", "דכיפורי", "לית", "ליה", "רשותא", "לאסטוני"]) ∧
    ([5,300,9,50].sum = 364 ∧ 365 - [5,300,9,50].sum = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 50).take 5 = ["בקריאת", "הגבר", "או", "סמוך", "לו"] ∧
     (words.drop 59).take 5 = ["וביוה\"כ", "מחצות", "וברגלים", "מאשמורה", "הראשונה"] ∧
     (words.drop 82).take 12 = ["קודם", "חצות", "יחזיר", "ומועלין", "בהן", "לאחר", "חצות", "לא", "יחזיר", "ואין", "מועלין", "בהן"]) ∧
    (start .ordinary = .nearCall ∧ start .atonement = .midnight ∧ start .festival = .firstWatch ∧ limbs true = (true,true) ∧ limbs false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AccusationAndTheMidnightLine
