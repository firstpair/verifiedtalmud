import VerifiedTalmud.Catalog
/-! 58b:3, 58b:6–7, 58b:12. For Rava’s five births in each of three months under Ben Azzai, each possible pair totals ten. Only Elul belongs to the qualifying pair under either boundary. The text declines an additional precaution against choosing another group. The prescribed count needs individual exits. The verse adds that the animals pass on their own, and Rav Huna discusses why another lure is avoided. These are requirements of the stated procedure. Rabbi Yosei son of Rabbi Yehuda uses the teaching attributed here to Abba Elazar ben Gomel, with Gimmel in the parallel at Beitzah 13b. Beginning with the two priestly portions, require both the extension to grain tithe and its analogy to animal tithe. -/
namespace Talmud.FiveInEachOfThreeMonths
open Catalog

def paragraph3 : List String := ["פשיטא", "מהו", "דתימא", "לגזור", "דילמא", "אתי", "למישקל", "מהנך", "קמ\"ל:"]
def paragraph6 : List String := ["גמ׳", "ת\"ר", "באי", "זה", "צד", "מעשר", "כונסן", "לדיר", "ועושה", "להם", "פתח", "קטן", "כדי", "שלא", "יהו", "שנים", "יכולין", "לצאת", "כאחד", "אימותיהם", "מבחוץ", "והם", "מבפנים", "וגועות", "ויוצאות", "לקראת", "אמן"]
def paragraph7 : List String := ["ולפקינהו", "אינהו", "יעבור", "כתיב", "ולא", "שיעבירוהו"]
def paragraph12 : List String := ["כשם", "שהתרומה", "גדולה", "ניטלת", "באומד", "ובמחשבה"]
def context58ap20 : List String := ["אמר", "רבא", "לדברי", "בן", "עזאי", "נולדו", "לו", "חמשה", "באב", "וחמשה", "באלול", "וחמשה", "בתשרי", "כונסן", "לדיר", "להתעשר"]
def context58bp8 : List String := ["ולשדי", "להו", "ירקא", "וליפקו", "לותיה", "אמר", "רב", "הונא", "גזירה", "משום", "לקוח", "ומשום", "יתום"]
def context58bp11 : List String := ["מאי", "טעמיה", "דר'", "יוסי", "בר'", "יהודה", "סבר", "ליה", "כאבא", "אלעזר", "בן", "גומל", "דתניא", "אבא", "אלעזר", "בן", "גומל", "אומר", "(במדבר", "יח,", "כז)", "ונחשב", "לכם", "תרומתכם", "בשתי", "תרומות", "הכתוב", "מדבר", "אחת", "תרומה", "גדולה", "ואחת", "תרומת", "מעשר"]
def context58bp1 : List String := ["ונוטל", "אחד", "מן", "האלולין", "והשאר", "פטורין", "ממה", "נפשך", "אי", "באחד", "באלול", "ר\"ה", "דאלול", "ותשרי", "מצטרפין", "ודאב", "פטורים", "ואי", "באחד", "בתשרי", "ר\"ה", "דאב", "ואלול", "מצטרפין", "דתשרי", "פטורין"]
def context59ap1 : List String := ["אף", "תרומת", "מעשר", "נטלת", "באומד", "ובמחשבה", "ומעשר", "קרייה", "רחמנא", "תרומה", "דכתיב", "(במדבר", "יח,", "כד)", "כי", "את", "מעשר", "בני", "ישראל", "אשר", "ירימו", "לה'", "תרומה", "נתתי", "ללוים", "לנחלה", "ואיתקש", "מעשר", "בהמה", "למעשר", "דגן", "מה", "מעשר", "דגן", "ניטל", "באומד", "ובמחשבה", "אף", "מעשר", "בהמה", "ניטל", "באומד", "ובמחשבה"]
def words : List String := paragraph3 ++ paragraph6 ++ paragraph7 ++ paragraph12

inductive Month where
  | av | elul | tishrei
  deriving DecidableEq
def inGroup (startsElul : Bool) (m : Month) :=
  if startsElul then decide (m ≠ .av) else decide (m ≠ .tishrei)
def passage (oneAtTime selfMoving : Bool) := oneAtTime && selfMoving
def byEstimate (first second : Bool) := first && second

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context58ap20.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «shimon-b-azzai» then decide ((context58ap20.drop 3).take 2 = ["בן", "עזאי"]) else
  if p = «rav-huna» then decide ((context58bp8.drop 5).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «abba-elazar-b-gimmel» then decide ((context58bp11.drop 13).take 5 = ["אבא", "אלעזר", "בן", "גומל", "אומר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((context58bp11.drop 3).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem overlap (m : Month) :
    (inPassage «rava» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (context58bp1.drop 12).take 3 = ["דאלול", "ותשרי", "מצטרפין"] ∧
     (context58bp1.drop 21).take 3 = ["דאב", "ואלול", "מצטרפין"] ∧
     (words.drop 3).take 6 = ["לגזור", "דילמא", "אתי", "למישקל", "מהנך", "קמ\"ל:"]) ∧
    (5 + 5 = 10 ∧ (inGroup true m = true ∧ inGroup false m = true ↔ m = .elul)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem exit (narrow walk : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 21).take 7 = ["כדי", "שלא", "יהו", "שנים", "יכולין", "לצאת", "כאחד"] ∧
     (words.drop 38).take 4 = ["יעבור", "כתיב", "ולא", "שיעבירוהו"]) ∧
    (passage narrow walk = false ↔ narrow = false ∨ walk = false) := by
  refine ⟨by decide, ?_⟩
  cases narrow <;> cases walk <;> decide

theorem estimation (grain animals : Bool) :
    (inPassage «abba-elazar-b-gimmel» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (context59ap1.drop 37).take 6 = ["אף", "מעשר", "בהמה", "ניטל", "באומד", "ובמחשבה"] ∧
     (words.drop 42).take 6 = ["כשם", "שהתרומה", "גדולה", "ניטלת", "באומד", "ובמחשבה"]) ∧
    (byEstimate grain animals = true ↔ grain = true ∧ animals = true) := by
  refine ⟨by decide, ?_⟩
  cases grain <;> cases animals <;> decide

end Talmud.FiveInEachOfThreeMonths
