import VerifiedTalmud.Catalog
/-! 92b:4, 92b:5–7, 92b:8–10, 92b:13–14. Treat the demonstrative as necessary for reading the singular object as restrictive. If it is missing, the singular alone has no effect on this test. Begin laundering with the internal sprinklings. The qualification for edible offerings concerns scouring and rinsing. An external animal offering enters the laundering list by extension. Assign the extension to the offering with more common features and the restriction to the bird despite its sprinkling. Test whether both decisions are indispensable. With a separate reason to report self-movement, the quoted validity is compatible with either assessment of carrying. The parallel southward movement illustrates the objection. -/
namespace Talmud.StartingPointForLaundering
open Catalog

def paragraph4 : List String := ["ואלא", "זאת", "ל\"ל", "אי", "לאו", "זאת", "הוי", "אמינא", "יאכלנה", "אורחיה", "דקרא", "קמ\"ל"]
def paragraph5 : List String := ["רבה", "אמר", "אמר", "קרא", "(ויקרא", "ו,", "כ)", "אשר", "יזה", "בהזאות", "הכתוב", "מדבר"]
def paragraph6 : List String := ["והתניא", "אע\"פ", "שאין", "הכתוב", "מדבר", "אלא", "בנאכלות", "לענין", "מריקה", "ושטיפה", "אבל", "לענין", "כיבוס", "אשר", "יזה", "כתיב"]
def paragraph7 : List String := ["אי", "הכי", "אחד", "הנאכלות", "ואחד", "הפנימיות", "אחד", "הפנימיות", "ואחד", "הנאכלות", "מיבעי", "ליה", "תני", "אחד", "הפנימיות", "ואחד", "הנאכלות"]
def paragraph8 : List String := ["אי", "הכי", "חטאת", "העוף", "נמי", "מיעט", "רחמנא", "זאת", "אי", "הכי", "חיצונה", "נמי", "לא", "ריבה", "רחמנא", "תורת"]
def paragraph9 : List String := ["ומה", "ראית", "מסתברא", "חטאת", "בהמה", "הוה", "ליה", "לרבויי", "שכן", "בהמה", "שחיטת", "צפון", "וקבלת", "כלי", "וקרן", "ואצבע", "וחודה", "ואישים"]
def paragraph10 : List String := ["אדרבה", "חטאת", "העוף", "הו\"ל", "לרבויי", "שכן", "הזאה", "כמותה", "הנך", "נפישין"]
def paragraph13 : List String := ["וליטעמיך", "גבי", "קדשי", "קדשים", "דקתני", "פירכסה", "ויצאה", "לדרום", "וחזרה", "כשרה", "הא", "הוציאה", "פסולה"]
def paragraph14 : List String := ["אלא", "האי", "יצתה", "לחוץ", "איצטריכא", "ליה", "ה\"נ", "יצתה", "לחוץ", "איצטריכא", "ליה"]
def context92bp3 : List String := ["רב", "יוסף", "אמר", "אמר", "קרא", "(ויקרא", "ו,", "יט)", "יאכלנה", "לזו", "ולא", "לאחרת", "בנאכלות", "מיעט", "הכתוב"]
def context92bp11 : List String := ["בעי", "רבי", "אבין", "חטאת", "העוף", "שהכניס", "דמה", "בצוארה", "בפנים", "מהו", "צוארה", "ככלי", "שרת", "דמי", "ומיפסיל"]
def context92bp12 : List String := ["או", "דלמא", "כצואר", "בהמה", "מדמה", "אמר", "רחמנא", "ולא", "בשרה", "ת\"ש", "פירכסה", "ונכנסה", "לפנים", "וחזרה", "כשירה", "הא", "הכניסה", "פסולה"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph13 ++ paragraph14

inductive Kind where
  | inner | outer | bird
  deriving DecidableEq
def restrictEating (thisWord singular : Bool) := thisWord && singular
def launder (broaden narrow : Bool) : Kind → Bool
  | .inner => true
  | .outer => broaden
  | .bird => !narrow
def reported (carryInvalid carried : Bool) := !(carried && carryInvalid)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context92bp3.drop 0).take 2 = ["רב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 2 = ["רבה", "אמר"]) else
  if p = «rabbi-avin-(ravin)» then decide ((context92bp11.drop 1).take 2 = ["רבי", "אבין"]) else
  false

theorem ordinaryDiction (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 8 = ["אי", "לאו", "זאת", "הוי", "אמינא", "יאכלנה", "אורחיה", "דקרא"]) ∧
    (restrictEating d true ≠ restrictEating d false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem primaryCase (b n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 19).take 5 = ["אשר", "יזה", "בהזאות", "הכתוב", "מדבר"] ∧
     (words.drop 31).take 6 = ["לענין", "מריקה", "ושטיפה", "אבל", "לענין", "כיבוס"] ∧
     (words.drop 52).take 5 = ["תני", "אחד", "הפנימיות", "ואחד", "הנאכלות"]) ∧
    (launder b n .inner = true ∧ (launder b n .outer = launder b n .inner ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

theorem extensionAndRestriction (b n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 62).take 3 = ["מיעט", "רחמנא", "זאת"] ∧
     (words.drop 76).take 5 = ["חטאת", "בהמה", "הוה", "ליה", "לרבויי"] ∧
     (words.drop 96).take 5 = ["שכן", "הזאה", "כמותה", "הנך", "נפישין"]) ∧
    ((launder b n .outer = true ∧ launder b n .bird = false) ↔ b = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

theorem movementByItself (b : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (context92bp12.drop 10).take 5 = ["פירכסה", "ונכנסה", "לפנים", "וחזרה", "כשירה"] ∧
     (words.drop 106).take 5 = ["פירכסה", "ויצאה", "לדרום", "וחזרה", "כשרה"] ∧
     (words.drop 120).take 5 = ["ה\"נ", "יצתה", "לחוץ", "איצטריכא", "ליה"]) ∧
    (reported b false = reported (!b) false ∧ reported b true ≠ reported (!b) true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.StartingPointForLaundering
