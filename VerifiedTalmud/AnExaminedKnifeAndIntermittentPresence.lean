import VerifiedTalmud.Catalog
import VerifiedTalmud.CheckTheKnifeAfter
/-! 3b:3, 3b:9–10, 3b:20–21. Rav Ashi’s reading faces a missing observation. After no advance check, two knives can give identical observational evidence in their absence even though the previously defined post-inspection test gives opposite decisions. Separate the excluded cases from the unestablished practitioner. For the particular doubt about fainting, assume a favorable answer whenever he is present for questioning. Only missing experience together with no answer makes the observer decisive. The next page completes the example with a string of birds. Compare direct supervision, intermittent presence and a successful eating test. Abaye infers from the opening and Rava from the conclusion. Only intermittent presence without either independent ground separates them. -/
namespace Talmud.AnExaminedKnifeAndIntermittentPresence
open Catalog

def paragraph3 : List String := ["אלא", "אישראל", "מומר", "אי", "דבדק", "סכין", "ונותן", "לו", "הא", "אמרת", "שוחט", "לכתחלה", "אלא", "דלא", "בדק", "אי", "דאיתיה", "לסכין", "ליבדקיה", "השתא", "ואי", "דליתיה", "לסכין", "כי", "אחרים", "רואין", "אותו", "מאי", "הוי", "דלמא", "בסכין", "פגומה", "שחיט", "קשיא"]
def paragraph9 : List String := ["חוץ", "מחרש", "שוטה", "וקטן", "דאפילו", "דיעבד", "נמי", "לא", "שמא", "ישהו", "שמא", "ידרסו", "ושמא", "יחלידו", "וכולן", "ששחטו", "אהייא", "אילימא", "אחרש", "שוטה", "וקטן", "עלה", "קאי", "ואם", "שחטו", "מיבעי", "ליה"]
def paragraph10 : List String := ["אלא", "אשאין", "מוחזקין", "והאמרת", "בברי", "לי", "סגי", "דליתיה", "קמן", "דלישייליה"]
def paragraph20 : List String := ["תנו", "רבנן", "שחיטת", "כותי", "מותרת", "במה", "דברים", "אמורים", "כשישראל", "עומד", "על", "גביו", "אבל", "בא", "ומצאו", "ששחט", "חותך", "כזית", "ונותן", "לו", "אכלו", "מותר", "לאכול", "משחיטתו", "ואם", "לאו", "אסור", "לאכול", "משחיטתו"]
def paragraph21 : List String := ["כיוצא", "בו", "מצא", "בידו"]
def context3bp11 : List String := ["רבינא", "ורבה", "בר", "עולא", "כאביי", "ורבא", "ורב", "אשי", "לא", "אמרי", "משום", "דקשיא", "להו", "וכולן"]
def context3bp8 : List String := ["ואיכא", "דאמרי", "רבינא", "אמר", "הכי", "קתני", "הכל", "שוחטין", "הכל", "מוחזקין", "שוחטין", "מוחזקין", "אע\"פ", "שאין", "מומחין", "בד\"א", "ששחטו", "לפנינו", "ב'", "וג'", "פעמים", "ולא", "נתעלף", "אבל", "לא", "שחט", "לפנינו", "ב'", "וג'", "פעמים", "לא", "ישחוט", "שמא", "יתעלף", "ואם", "שחט", "ואמר", "ברי", "לי", "שלא", "נתעלפתי", "שחיטתו", "כשרה"]
def context4ap2 : List String := ["אביי", "דייק", "מרישא", "רבא", "דייק", "מסיפא", "אביי", "דייק", "מרישא", "טעמא", "דישראל", "עומד", "על", "גביו", "אבל", "יוצא", "ונכנס", "לא"]
def context4ap3 : List String := ["רבא", "דייק", "מסיפא", "טעמא", "דבא", "ומצאו", "ששחט", "אבל", "יוצא", "ונכנס", "שפיר", "דמי"]
def context3bp1 : List String := ["בודק", "סכין", "ונותן", "לו", "ומותר", "לאכול", "משחיטתו", "אבל", "לא", "בדק", "ונתן", "לו", "לא", "ישחוט", "ואם", "שחט", "בודק", "סכינו", "אחריו", "נמצאת", "סכינו", "יפה", "מותר", "לאכול", "משחיטתו", "ואם", "לאו", "אסור", "לאכול", "משחיטתו"]
def context3ap13 : List String := ["רב", "אשי", "אמר", "הכי", "קתני", "הכל", "שוחטין", "ואפילו", "ישראל", "מומר", "מומר", "למאי", "לאכול", "נבילות", "לתיאבון", "וכדרבא", "דאמר", "רבא", "ישראל", "מומר", "אוכל", "נבילות", "לתיאבון"]
def context4ap1 : List String := ["דקוריא", "של", "צפרים", "קוטע", "ראשו", "של", "אחד", "מהן", "ונותן", "לו", "אכלו", "מותר", "לאכול", "משחיטתו", "ואם", "לאו", "אסור", "לאכול", "משחיטתו"]
def context4ap4 : List String := ["ולאביי", "קשיא", "סיפא", "אמר", "לך", "יוצא", "ונכנס", "נמי", "בא", "ומצאו", "קרי", "ליה", "ולרבא", "קשיא", "רישא", "אמר", "לך", "יוצא", "ונכנס", "נמי", "כעומד", "על", "גביו", "דמי"]
def words : List String := paragraph3 ++ paragraph9 ++ paragraph10 ++ paragraph20 ++ paragraph21

def evidence (available good watched : Bool) := (available && good, watched)
def established (prior answers seen : Bool) := prior || answers || seen
def allowed (steady comesGoes testPassed rava : Bool) :=
  steady || (comesGoes && rava) || testPassed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context3bp11.drop 6).take 2 = ["ורב", "אשי"]) else
  if p = «ravina-(i)» then decide ((context3bp8.drop 2).take 1 = ["רבינא"]) else
  if p = «abaye» then decide ((context4ap2.drop 0).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context4ap3.drop 0).take 1 = ["רבא"]) else
  false

theorem indistinguishable (available seen : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context3bp1.drop 19).take 3 = ["נמצאת", "סכינו", "יפה"] ∧
     (context3ap13.drop 0).take 5 = ["רב", "אשי", "אמר", "הכי", "קתני"] ∧
     (words.drop 23).take 11 = ["כי", "אחרים", "רואין", "אותו", "מאי", "הוי", "דלמא", "בסכין", "פגומה", "שחיט", "קשיא"]) ∧
    ((evidence available true seen = evidence available false seen ↔ available = false) ∧ CheckTheKnifeAfter.permitted4280 true ≠ CheckTheKnifeAfter.permitted4280 false) := by
  refine ⟨by decide, ?_⟩
  cases available <;> cases seen <;> decide

theorem fainting (prior answer : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 48).take 3 = ["וכולן", "ששחטו", "אהייא"] ∧
     (words.drop 68).take 3 = ["דליתיה", "קמן", "דלישייליה"]) ∧
    (established prior answer true ≠ established prior answer false ↔ prior = false ∧ answer = false) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> cases answer <;> decide

theorem twoInferences (steady intermittent testPassed : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context4ap1.drop 0).take 3 = ["דקוריא", "של", "צפרים"] ∧
     (context4ap4.drop 17).take 7 = ["יוצא", "ונכנס", "נמי", "כעומד", "על", "גביו", "דמי"] ∧
     (words.drop 79).take 4 = ["כשישראל", "עומד", "על", "גביו"] ∧
     (words.drop 100).take 4 = ["כיוצא", "בו", "מצא", "בידו"]) ∧
    (allowed steady intermittent testPassed true ≠ allowed steady intermittent testPassed false ↔ steady = false ∧ intermittent = true ∧ testPassed = false) := by
  refine ⟨by decide, ?_⟩
  cases steady <;> cases intermittent <;> cases testPassed <;> decide

end Talmud.AnExaminedKnifeAndIntermittentPresence
