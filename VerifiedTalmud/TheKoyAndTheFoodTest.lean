import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21a:12–13, 21a:14, 21a:18, 21a:19–20, 21a:21–22. For the koy considered a distinct creature, the hip feature supports the first rule. The analogy from other inclusions supports both carcass impurity and slaughter. Removing that analogy leaves the first component unchanged. The passage invokes susceptibility to food impurity. Given the required preparation, the counterexample turns on intention for human consumption, a condition the following discussion examines. Limit this path to food impurity to the case cut during life, as the reply does. The two settings differ only when intention and preparation are both present. Take the objection about meat as common ground. With Beit Hillel represented by true, only the blood case separates the schools. Among the named carcasses, the nonkosher animal always requires intention, the kosher animal never does, and a kosher bird depends on location. Preparation is unnecessary in these examples. -/
namespace Talmud.TheKoyAndTheFoodTest
open Catalog

def paragraph12 : List String := ["גיד", "הנשה", "מנלן", "(בראשית", "לב,", "לג)", "בכף", "הירך", "תליה", "רחמנא", "והא", "אית", "ליה", "כף", "הירך"]
def paragraph13 : List String := ["טומאתו", "ושחיטה", "מנלן", "סברא", "מדלכל", "מילי", "רבייה", "רחמנא", "כבהמה", "טומאתו", "ושחיטתו", "נמי", "כבהמה"]
def paragraph14 : List String := ["אמר", "מר", "אוציא", "דם", "מהלכי", "שתים", "שיש", "בהן", "טומאה", "חמורה", "ואין", "בהן", "טומאה", "קלה", "ורמינהי", "החותך", "מן", "האדם", "צריך", "מחשבה", "והכשר"]
def paragraph18 : List String := ["מ\"מ", "קתני", "מחשבה", "ומחשבה", "לטומאה", "קלה", "היא", "ה\"מ", "מחיים", "אבל", "לאחר", "מיתה", "טמא", "הוא", "טומאה", "חמורה"]
def paragraph19 : List String := ["דכוותה", "גבי", "בהמה", "לאחר", "מיתה", "אי", "בשר", "מטמא", "טומאה", "חמורה", "ואם", "דם", "מטמא", "טומאה", "חמורה"]
def paragraph20 : List String := ["דתנן", "דם", "נבילות", "בית", "שמאי", "מטהרין", "ובית", "הלל", "מטמאין"]
def paragraph21 : List String := ["לא", "נצרכא", "אלא", "לכדתנן", "נבלת", "בהמה", "טמאה", "בכל", "מקום", "נבלת", "עוף", "הטהור", "בכפרים", "צריך", "מחשבה", "ואין", "צריך", "הכשר"]
def paragraph22 : List String := ["נבלת", "בהמה", "טהורה", "בכל", "מקום", "ונבלת", "עוף", "טהור", "וחלב", "בשוקים", "אין", "צריכין", "לא", "מחשבה", "ולא", "הכשר"]
def context21ap10 : List String := ["אמר", "רב", "אדא", "בר", "אבין", "לאתויי", "דמו", "של", "כוי", "מאי", "קסבר", "אי", "קסבר", "כוי", "ספיקא", "הוא", "איצטריך", "קרא", "למיסר", "ספיקא", "אלא", "קסבר", "כוי", "בריה", "בפני", "עצמו", "הוא"]
def context21ap11 : List String := ["אשכחן", "דמו", "חלבו", "מנלן", "(ויקרא", "ז,", "כג)", "מכל", "חלב", "נבלתו", "מנלן", "(דברים", "יד,", "כא)", "מכל", "נבלה"]
def context21ap15 : List String := ["וקשיא", "לן", "מחשבה", "למה", "לי", "תעשה", "חתיכה", "שלו", "מחשבה", "ואר\"ל", "בחותכו", "לכלב", "ומחשבה", "לכלב", "לאו", "מחשבה", "היא"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22

def derived (hip analogy : Bool) := (hip, analogy, analogy)
def food (intended prepared : Bool) := intended && prepared
def light (living intended prepared : Bool) := living && food intended prepared
def requiresThought (nonKosherAnimal bird village : Bool) :=
  nonKosherAnimal || (bird && village)

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-avin» then decide ((context21ap10.drop 0).take 5 = ["אמר", "רב", "אדא", "בר", "אבין"]) else
  false

theorem twoRoutes (h a : Bool) :
    (inPassage «rav-adda-b-avin» = true ∧
     (context21ap10.drop 22).take 5 = ["כוי", "בריה", "בפני", "עצמו", "הוא"] ∧
     (context21ap11.drop 7).take 4 = ["מכל", "חלב", "נבלתו", "מנלן"] ∧
     (words.drop 6).take 9 = ["בכף", "הירך", "תליה", "רחמנא", "והא", "אית", "ליה", "כף", "הירך"] ∧
     (words.drop 24).take 4 = ["טומאתו", "ושחיטתו", "נמי", "כבהמה"]) ∧
    ((derived h true).1 = (derived h false).1 ∧ (derived h a = (true,true,true) ↔ h = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem challenge (i : Bool) :
    ((context21ap15.drop 10).take 2 = ["בחותכו", "לכלב"] ∧
     (words.drop 30).take 4 = ["אוציא", "דם", "מהלכי", "שתים"] ∧
     (words.drop 43).take 6 = ["החותך", "מן", "האדם", "צריך", "מחשבה", "והכשר"]) ∧
    (food i true ≠ food i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem time (i p : Bool) :
    ((words.drop 52).take 13 = ["ומחשבה", "לטומאה", "קלה", "היא", "ה\"מ", "מחיים", "אבל", "לאחר", "מיתה", "טמא", "הוא", "טומאה", "חמורה"]) ∧
    (light true i p ≠ light false i p ↔ i = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

theorem bloodDispute (meat school : Bool) :
    ((words.drop 70).take 10 = ["אי", "בשר", "מטמא", "טומאה", "חמורה", "ואם", "דם", "מטמא", "טומאה", "חמורה"] ∧
     (words.drop 81).take 8 = ["דם", "נבילות", "בית", "שמאי", "מטהרין", "ובית", "הלל", "מטמאין"]) ∧
    ((meat || school) ≠ (meat || !school) ↔ meat = false) := by
  refine ⟨by decide, ?_⟩
  cases meat <;> cases school <;> decide

theorem locations (n b : Bool) :
    ((words.drop 98).take 9 = ["נבלת", "עוף", "הטהור", "בכפרים", "צריך", "מחשבה", "ואין", "צריך", "הכשר"] ∧
     (words.drop 107).take 16 = ["נבלת", "בהמה", "טהורה", "בכל", "מקום", "ונבלת", "עוף", "טהור", "וחלב", "בשוקים", "אין", "צריכין", "לא", "מחשבה", "ולא", "הכשר"]) ∧
    (requiresThought n b true ≠ requiresThought n b false ↔ n = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

end Talmud.TheKoyAndTheFoodTest
