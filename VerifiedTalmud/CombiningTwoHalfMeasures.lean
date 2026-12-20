import VerifiedTalmud.Catalog
/-! 31b:5–6, 31b:10–12, 31b:14. Use two half-olive quantities. Rabbi Yirmeya appeals to Rabbi Eliezer to allow the unconventional object. Abaye restricts the inference to eating food ordinarily eaten. Even though each half is assigned its ordinary use, the two belong to different modes of consumption. Requiring the same mode defeats exactly this apparent combination. Restrict to the listed classes whose slaughter counts for intent. Under the mishna’s stated proviso, ritual impurity alone differs from impurity with contact. -/
namespace Talmud.CombiningTwoHalfMeasures
open Catalog

def paragraph5 : List String := ["לאכול", "כחצי", "זית", "ולהקטיר", "כחצי", "זית", "כשר:", "טעמא", "דלאכול", "ולהקטיר", "הא", "לאכול", "ולאכול", "דבר", "שאין", "דרכו", "לאכול", "מצטרף"]
def paragraph6 : List String := ["הא", "קתני", "רישא", "לאכול", "את", "שדרכו", "לאכול", "(מצטרף)", "את", "שדרכו", "לאכול", "אין", "שאין", "דרכו", "לא"]
def paragraph10 : List String := ["אלא)", "אי", "לאכול", "ולהקטיר", "מדוקיא", "דרישא", "ש\"מ", "לאכול", "דבר", "שדרכו", "לאכול", "אין", "שאין", "דרכו", "לאכול", "לא"]
def paragraph11 : List String := ["השתא", "ומה", "לאכול", "ולאכול", "דבר", "שאין", "דרכו", "לאכול", "לא", "מצטרף", "לאכול", "ולהקטיר", "מיבעי"]
def paragraph12 : List String := ["לאכול", "ולהקטיר", "איצטריך", "ס\"ד", "אמינא", "התם", "הוא", "דלאו", "כי", "אורחיה", "קא", "מחשב", "אבל", "הכא", "דבהאי", "כי", "אורחיה", "ובהאי", "כי", "אורחיה", "אימא", "ליצטרף", "קא", "משמע", "לן:"]
def paragraph14 : List String := ["מתני׳", "כל", "הפסולין", "ששחטו", "שחיטתן", "כשרה", "שהשחיטה", "כשרה", "בזרים", "ובנשים", "ובעבדים", "ובטמאים", "ואפילו", "בקדשי", "קדשים", "ובלבד", "שלא", "יהיו", "טמאים", "נוגעין", "בבשר", "לפיכך", "הן", "פוסלין", "במחשבה"]
def context31bp7 : List String := ["אמר", "רבי", "ירמיה", "הא", "מני", "רבי", "אליעזר", "היא", "דאמר", "מחשבין", "מאכילת", "אדם", "לאכילת", "מזבח", "ומאכילת", "מזבח", "לאכילת", "אדם", "דתנן", "השוחט", "את", "הזבח", "לאכול", "דבר", "שאין", "דרכו", "לאכול", "ולהקטיר", "דבר", "שאין", "דרכו", "להקטיר", "כשר", "ורבי", "אליעזר", "פוסל"]
def context31bp8 : List String := ["אביי", "אמר", "אפי'", "תימא", "רבנן", "ולא", "תימא", "הא", "לאכול", "ולאכול", "דבר", "שאין", "דרכו", "לאכול", "אלא", "אימא", "הא", "לאכול", "ולאכול", "דבר", "שדרכו", "לאכול"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph14

def combine (same normal crossAllowed : Bool) := same && (normal || crossAllowed)
def slaughter (impure touch : Bool) := !(impure && touch)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context31bp7.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context31bp7.drop 5).take 2 = ["רבי", "אליעזר"]) else
  if p = «abaye» then decide ((context31bp8.drop 0).take 1 = ["אביי"]) else
  false

theorem twoReadings (same normal : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (context31bp8.drop 14).take 8 = ["אלא", "אימא", "הא", "לאכול", "ולאכול", "דבר", "שדרכו", "לאכול"] ∧
     (words.drop 7).take 3 = ["טעמא", "דלאכול", "ולהקטיר"] ∧
     (words.drop 26).take 7 = ["את", "שדרכו", "לאכול", "אין", "שאין", "דרכו", "לא"]) ∧
    (combine same normal true ≠ combine same normal false ↔ same = true ∧ normal = false) := by
  refine ⟨by decide, ?_⟩
  cases same <;> cases normal <;> decide

theorem twoNormalActs (same : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 45).take 4 = ["שאין", "דרכו", "לאכול", "לא"] ∧
     (words.drop 59).take 3 = ["לאכול", "ולהקטיר", "מיבעי"] ∧
     (words.drop 76).take 6 = ["דבהאי", "כי", "אורחיה", "ובהאי", "כי", "אורחיה"]) ∧
    (combine same true false ≠ true ↔ same = false) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem newChapter (impure t : Bool) :
    ((words.drop 88).take 5 = ["כל", "הפסולין", "ששחטו", "שחיטתן", "כשרה"] ∧
     (words.drop 102).take 6 = ["ובלבד", "שלא", "יהיו", "טמאים", "נוגעין", "בבשר"] ∧
     (words.drop 108).take 4 = ["לפיכך", "הן", "פוסלין", "במחשבה"]) ∧
    (slaughter impure t = false ↔ impure = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases impure <;> cases t <;> decide

end Talmud.CombiningTwoHalfMeasures
