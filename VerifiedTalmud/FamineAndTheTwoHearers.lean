import VerifiedTalmud.Catalog
import VerifiedTalmud.WhoDirectedTheFlame
/-! 60b:7, 60b:15. Model the lepers’ stated alternatives, certain death if they remain and possible survival outside. Record only the existence of a survival possibility in their story. Rabbi Yitzḥak Nappaḥa gives Rav Ami and Rav Asi the teaching about rebuilding Zion and a legal interpretation. Reuse the shift from property to personal action on 22b. The passage leaves which listener requested which teaching open. -/
namespace Talmud.FamineAndTheTwoHearers
open Catalog

def paragraph7 : List String := ["מאי", "ואומר", "וכי", "תימא", "ה\"מ", "היכא", "דליכא", "ספק", "נפשות", "אבל", "היכא", "דאיכא", "ספק", "נפשות", "לא", "ת\"ש", "(מלכים", "ב", "ז,", "ד)", "לכו", "ונפלה", "אל", "מחנה", "ארם", "אם", "יחיונו", "נחיה"]
def paragraph15 : List String := ["שמעתתא", "פתח", "הכתוב", "בנזקי", "ממונו", "וסיים", "בנזקי", "גופו", "לומר", "לך", "אשו", "משום", "חציו:"]
def context60bp6 : List String := ["ת\"ר", "רעב", "בעיר", "פזר", "רגליך", "שנא'", "(בראשית", "יב,", "י)", "ויהי", "רעב", "בארץ", "וירד", "אברם", "מצרימה", "[לגור]", "(ויגר)", "שם", "ואומר", "(מלכים", "ב", "ז,", "ד)", "אם", "אמרנו", "נבא", "העיר", "והרעב", "בעיר", "ומתנו", "שם"]
def context60bp11 : List String := ["יתיב", "רב", "אמי", "ורב", "אסי", "קמיה", "דר'", "יצחק", "נפחא", "מר", "א\"ל", "לימא", "מר", "שמעתתא", "ומר", "א\"ל", "לימא", "מר", "אגדתא", "פתח", "למימר", "אגדתא", "ולא", "שביק", "מר", "פתח", "למימר", "שמעתתא", "ולא", "שביק", "מר"]
def context60bp13 : List String := ["אמר", "להן", "אי", "הכי", "אימא", "לכו", "מלתא", "דשויא", "לתרוייכו", "(שמות", "כב,", "ה)", "כי", "תצא", "אש", "ומצאה", "קוצים", "תצא", "מעצמה", "שלם", "ישלם", "המבעיר", "את", "הבערה", "אמר", "הקב\"ה", "עלי", "לשלם", "את", "הבערה", "שהבערתי"]
def context60bp14 : List String := ["אני", "הציתי", "אש", "בציון", "שנאמר", "(איכה", "ד,", "יא)", "ויצת", "אש", "בציון", "ותאכל", "יסודותיה", "ואני", "עתיד", "לבנותה", "באש", "שנאמר", "(זכריה", "ב,", "ט)", "ואני", "אהיה", "לה", "חומת", "אש", "סביב", "ולכבוד", "אהיה", "בתוכה"]
def words : List String := paragraph7 ++ paragraph15

def survival (staying plight chanceOutside : Bool) := if staying then !plight else chanceOutside
def bothHearers (aggada legal : Bool) := aggada && legal

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((context60bp6.drop 12).take 3 = ["וירד", "אברם", "מצרימה"]) else
  if p = «rabbi-ammi» then decide ((context60bp11.drop 1).take 2 = ["רב", "אמי"]) else
  if p = «rabbi-assi» then decide ((context60bp11.drop 3).take 2 = ["ורב", "אסי"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((context60bp11.drop 5).take 4 = ["קמיה", "דר'", "יצחק", "נפחא"]) else
  false

theorem secondText (chance : Bool) :
    (inPassage «abraham» = true ∧
     (context60bp6.drop 27).take 4 = ["והרעב", "בעיר", "ומתנו", "שם"] ∧
     (words.drop 2).take 7 = ["וכי", "תימא", "ה\"מ", "היכא", "דליכא", "ספק", "נפשות"] ∧
     (words.drop 20).take 8 = ["לכו", "ונפלה", "אל", "מחנה", "ארם", "אם", "יחיונו", "נחיה"]) ∧
    ((survival false true chance = true ∧ survival true true chance = false) ↔ chance = true) := by
  refine ⟨by decide, ?_⟩
  cases chance <;> decide

theorem twoRequests (story opening closing : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (context60bp13.drop 12).take 5 = ["כי", "תצא", "אש", "ומצאה", "קוצים"] ∧
     (context60bp14.drop 13).take 4 = ["ואני", "עתיד", "לבנותה", "באש"] ∧
     (words.drop 28).take 13 = ["שמעתתא", "פתח", "הכתוב", "בנזקי", "ממונו", "וסיים", "בנזקי", "גופו", "לומר", "לך", "אשו", "משום", "חציו:"]) ∧
    (bothHearers story (WhoDirectedTheFlame.arrowClue opening closing) = true ↔ story = true ∧ opening = true ∧ closing = true) := by
  refine ⟨by decide, ?_⟩
  cases story <;> cases opening <;> cases closing <;> decide

end Talmud.FamineAndTheTwoHearers
