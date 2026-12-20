import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55b:6, 55b:7–8, 55b:9–10, 55b:14, 55b:21, 55b:22. Following Rav Yehuda of Diskarta, allow the earlier language to be occupied by counting. A separate explicit declaration can supply the impurity rule even under that allocation. Limit this inference to the route of direct contact. Holding the substance otherwise eligible, the expansion changes classification only for an additional substance that touched the recipient. Compare the proposed rule independent of touching with the stated contact condition. A qualifying substance missing the recipient is the deciding case. Separate transmission by carrying from the effect of contact on clothing. In the reading of Reish Lakish and the school of Rabbi Yishmael the word about purity supplies both conclusions. Tears and milk have direct drinking language in the prooftexts. For wound blood, test the proposed extension of the category of liquids from fatal to nonfatal injury. Do not infer a higher degree of impurity merely from classification as liquid. Use the stated counterexample of blood from the same location. Test the pair of assigned statuses against every rule that returns a single verdict for that common origin. The verse supplies a separate inclusion. -/
namespace Talmud.TwoUsesOfThePurityClause
open Catalog

def paragraph6 : List String := ["כתב", "רחמנא", "זובו", "טמא", "והשתא", "דאמר", "רחמנא", "זובו", "טמא", "הוא", "דרוש", "ביה", "נמי", "האי"]
def paragraph7 : List String := ["והרוק", "רוק", "מנלן", "דתניא", "(ויקרא", "טו", ")", "וכי", "ירוק", "יכול", "אע\"פ", "שלא", "נגע", "ת\"ל", "בטהור", "עד", "שיגע", "בטהור"]
def paragraph8 : List String := ["אין", "לי", "אלא", "רוקו", "כיחו", "וניעו", "ומי", "האף", "שלו", "מנין", "ת\"ל", "וכי", "ירוק"]
def paragraph9 : List String := ["אמר", "מר", "יכול", "אע\"פ", "שלא", "נגע", "מהיכא", "תיתי"]
def paragraph10 : List String := ["סד\"א", "נילף", "רוק", "רוק", "מיבמה", "מה", "התם", "אע\"פ", "דלא", "נגע", "אף", "ה\"נ", "דלא", "נגע", "קמ\"ל"]
def paragraph14 : List String := ["ואימא", "כמשא", "דשרץ", "א\"כ", "נכתוב", "קרא", "באדם", "מאי", "בטהור", "ש\"מ", "תרתי"]
def paragraph21 : List String := ["דמעת", "עינו", "דכתיב", "(תהלים", "פ,", "ו)", "ותשקמו", "בדמעות", "שליש", "ודם", "מגפתו", "דכתיב", "(במדבר", "כג,", "כד)", "ודם", "חללים", "ישתה", "מה", "לי", "קטליה", "כוליה", "מה", "לי", "קטליה", "פלגיה", "חלב", "האשה", "דכתיב", "(שופטים", "ד,", "יט)", "ותפתח", "את", "נאד", "החלב", "ותשקהו"]
def paragraph22 : List String := ["מימי", "רגליו", "מנלן", "דתניא", "זובו", "טמא", "וזאת", "לרבות", "מימי", "רגליו", "לטומאה", "והלא", "דין", "הוא", "ומה", "רוק", "הבא", "ממקום", "טהרה", "טמא", "מימי", "רגליו", "הבאין"]
def context55bp4 : List String := ["אמר", "רב", "יהודה", "מדסקרתא", "איצטריך", "סד\"א", "שעיר", "המשתלח", "יוכיח", "שגורם", "טומאה", "לאחרים", "והוא", "עצמו", "טהור", "ואי", "משום", "הזב", "את", "זובו", "למניינא", "הוא", "דאתא"]
def context55bp5 : List String := ["זוב", "חד", "זובו", "תרתי", "ובשלישי", "אקשיה", "רחמנא", "לנקבה"]
def context55bp11 : List String := ["ואימר", "הני", "מילי", "במגע", "אבל", "במשא", "לא", "מידי", "דהוה", "אשרץ", "אמר", "ריש", "לקיש", "תנא", "דבי", "רבי", "ישמעאל", "אמר", "קרא", "בטהור", "מה", "שביד", "טהור", "טמאתי", "לך"]
def context55bp13 : List String := ["אמר", "ריש", "לקיש", "וכן", "תנא", "דבי", "רבי", "ישמעאל", "אמר", "קרא", "בטהור", "טהרה", "שטהרתי", "לך", "במקום", "אחר", "טמאתי", "לך", "כאן", "ואיזה", "זה", "זה", "מגע", "נבלה"]
def context56ap1 : List String := ["ממקום", "טמא", "אינו", "דין", "שיהו", "טמאין", "דם", "היוצא", "מפי", "האמה", "יוכיח", "שבא", "ממקום", "טמא", "וטהור", "אף", "אתה", "אל", "תתמה", "על", "זה", "שאע\"פ", "שבא", "ממקום", "טומאה", "יהיה", "טהור", "ת\"ל", "זובו", "טמא", "וזאת", "לרבות", "מימי", "רגליו", "לטומאה"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph14 ++ paragraph21 ++ paragraph22

def coversBoth (countOnly spare : Bool) := !countOnly || spare
def contactCase (qualifies touched : Bool) := qualifies && touched
def interpreted (carry garment : Bool) := (carry,garment)
def liquid (named extended : Bool) := named || extended

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-of-diskarta» then decide ((context55bp4.drop 1).take 3 = ["רב", "יהודה", "מדסקרתא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context55bp11.drop 10).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context55bp13.drop 4).take 4 = ["תנא", "דבי", "רבי", "ישמעאל"]) else
  false

theorem count (c : Bool) :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     (context55bp5.drop 0).take 4 = ["זוב", "חד", "זובו", "תרתי"] ∧
     (words.drop 0).take 4 = ["כתב", "רחמנא", "זובו", "טמא"] ∧
     (words.drop 10).take 4 = ["דרוש", "ביה", "נמי", "האי"]) ∧
    (coversBoth c true ≠ coversBoth c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem substances (ordinary extra t : Bool) :
    ((words.drop 28).take 4 = ["בטהור", "עד", "שיגע", "בטהור"] ∧
     (words.drop 36).take 6 = ["כיחו", "וניעו", "ומי", "האף", "שלו", "מנין"]) ∧
    (contactCase (ordinary || extra) t ≠ contactCase ordinary t ↔ ordinary = false ∧ extra = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> cases extra <;> cases t <;> decide

theorem comparison (q t : Bool) :
    ((words.drop 47).take 6 = ["יכול", "אע\"פ", "שלא", "נגע", "מהיכא", "תיתי"] ∧
     (words.drop 54).take 4 = ["נילף", "רוק", "רוק", "מיבמה"]) ∧
    (contactCase q true ≠ contactCase q t ↔ q = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases t <;> decide

theorem both (c g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context55bp13.drop 19).take 5 = ["ואיזה", "זה", "זה", "מגע", "נבלה"] ∧
     (words.drop 71).take 8 = ["א\"כ", "נכתוב", "קרא", "באדם", "מאי", "בטהור", "ש\"מ", "תרתי"]) ∧
    (interpreted true g = interpreted c true ↔ c = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

theorem wound (n : Bool) :
    ((words.drop 79).take 2 = ["דמעת", "עינו"] ∧
     (words.drop 97).take 8 = ["מה", "לי", "קטליה", "כוליה", "מה", "לי", "קטליה", "פלגיה"] ∧
     (words.drop 105).take 2 = ["חלב", "האשה"]) ∧
    (liquid n true ≠ liquid n false ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem counterexample (x : Bool) :
    ((context56ap1.drop 6).take 5 = ["דם", "היוצא", "מפי", "האמה", "יוכיח"] ∧
     (context56ap1.drop 30).take 5 = ["וזאת", "לרבות", "מימי", "רגליו", "לטומאה"] ∧
     (words.drop 122).take 5 = ["וזאת", "לרבות", "מימי", "רגליו", "לטומאה"]) ∧
    (¬ (x = false ∧ x = true)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TwoUsesOfThePurityClause
