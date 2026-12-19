import VerifiedTalmud.Catalog
/-! 3b:1–7. Number Sunday one and Wednesday four. Among the two proposed days preceding a sitting of the court, require three days for preparing the meal since the Sabbath. This is the ordinary schedule before the emergency provisions. Rabba describes a temporary threat, the problems with a blanket public assurance, and an accepted Tuesday practice that leaves the rule intact. Rava’s next example of a separate constraint involving troops illustrates the express Monday permission. Test the earliest day in these branches. -/
namespace Talmud.PreparationDaysAndTheTemporaryDanger
open Catalog

def paragraph1 : List String := ["מאי", "שקדו", "דתניא", "מפני", "מה", "אמרו", "בתולה", "נשאת", "ליום", "הרביעי", "שאם", "היה", "לו", "טענת", "בתולים", "היה", "משכים", "לב\"ד", "ותנשא", "באחד", "בשבת", "ואם", "היה", "לו", "טענת", "בתולים", "היה", "משכים", "לב\"ד", "שקדו", "חכמים", "על", "תקנת", "בנות", "ישראל", "שיהא", "אדם", "טורח", "בסעודה", "שלשה", "ימים", "אחד", "בשבת", "ושני", "בשבת", "ושלישי", "בשבת", "וברביעי", "כונסה"]
def paragraph2 : List String := ["ומסכנה", "ואילך", "נהגו", "העם", "לכנוס", "בשלישי", "ולא", "מיחו", "בידם", "חכמים", "ובשני", "לא", "יכנוס", "ואם", "מחמת", "האונס", "מותר", "ומפרישין", "את", "החתן", "מן", "הכלה", "לילי", "שבת", "תחלה", "מפני", "שהוא", "עושה", "חבורה"]
def paragraph3 : List String := ["מאי", "סכנה", "אילימא", "דאמרי", "בתולה", "הנשאת", "ליום", "הרביעי", "תיהרג", "נהגו", "לגמרי", "ניעקריה"]
def paragraph4 : List String := ["אמר", "רבה", "דאמרי", "בתולה", "הנשאת", "ביום", "הרביעי", "תיבעל", "להגמון", "תחלה", "האי", "סכנה", "אונס", "הוא", "משום", "דאיכא", "צנועות", "דמסרן", "נפשייהו", "לקטלא", "ואתיין", "לידי", "סכנה"]
def paragraph5 : List String := ["ולידרוש", "להו", "דאונס", "שרי", "איכא", "פרוצות", "ואיכא", "נמי", "כהנות"]
def paragraph6 : List String := ["וליעקריה", "גזירה", "עבידא", "דבטלא", "ותקנתא", "דרבנן", "מקמי", "גזירה", "לא", "עקרינן", "אי", "הכי", "בשלישי", "נמי", "אתי", "ובעיל", "מספיקא", "לא", "עקר", "נפשיה"]
def paragraph7 : List String := ["ובשני", "לא", "יכנוס", "ואם", "מחמת", "האונס", "מותר", "מאי", "אונס", "אילימא", "הא", "דאמרן", "התם", "קרי", "ליה", "סכנה", "והכא", "קא", "קרי", "ליה", "אונס", "ותו", "התם", "נהגו", "הכא", "מותר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
def context3bp4 : List String := ["אמר", "רבה", "דאמרי", "בתולה", "הנשאת", "ביום", "הרביעי", "תיבעל", "להגמון", "תחלה", "האי", "סכנה", "אונס", "הוא", "משום", "דאיכא", "צנועות", "דמסרן", "נפשייהו", "לקטלא", "ואתיין", "לידי", "סכנה"]
def context3bp8 : List String := ["אמר", "רבא", "דאמרי", "שר", "צבא", "בא", "לעיר", "ה\"ד", "אי", "דאתי", "וחליף", "ליעכב", "לא", "צריכא", "דאתי", "וקבע", "בג'", "מיהא", "לכנוס", "אספרווא", "דידיה", "בג'", "קאתו"]
def ordinary (weekday : Nat) := 3 ≤ weekday - 1 ∧ (weekday = 1 ∨ weekday = 4)
def earlier (danger force : Bool) := if force then 2 else if danger then 3 else 4
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context3bp4.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rava» then decide ((context3bp8.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (d : Nat) :
    ((words.drop 35).take 6 = ["שיהא", "אדם", "טורח", "בסעודה", "שלשה", "ימים"] ∧
     (words.drop 47).take 2 = ["וברביעי", "כונסה"] ∧
     (words.drop 49).take 2 = ["ומסכנה", "ואילך"] ∧
     (words.drop 59).take 3 = ["ובשני", "לא", "יכנוס"]) ∧
    (ordinary d ↔ d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary
  omega

theorem consequence (d f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 87).take 3 = ["נהגו", "לגמרי", "ניעקריה"] ∧
     (words.drop 110).take 3 = ["ואתיין", "לידי", "סכנה"] ∧
     (words.drop 119).take 3 = ["ואיכא", "נמי", "כהנות"] ∧
     (words.drop 123).take 3 = ["גזירה", "עבידא", "דבטלא"] ∧
     (words.drop 164).take 4 = ["התם", "נהגו", "הכא", "מותר"]) ∧
    (((context3bp8.drop 3).take 4 = ["שר", "צבא", "בא", "לעיר"]) ∧ ((earlier d f = 3 ↔ d = true ∧ f = false) ∧ (earlier d f = 2 ↔ f = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

end Talmud.PreparationDaysAndTheTemporaryDanger
