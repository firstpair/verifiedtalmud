import VerifiedTalmud.Catalog
/-! 10a:10–15. Rava supports Rav Huna against Rav Ḥisda. In the comparison with a later notch after breaking bones, distinguish a flaw found on the subject of the act from one found only in the tool. Assume at least one order is possible. Only displacement certainly after the cutting is safe under both-order testing. The reply includes doubts about a pause or pressure in the act itself. -/
namespace Talmud.LocalizingTheDoubtInSlaughter
open Catalog

def paragraph10 : List String := ["ה\"נ", "העמד", "בהמה", "על", "חזקתה", "ואימר", "לא", "נשחטה", "הרי", "שחוטה", "לפניך"]
def paragraph11 : List String := ["ה\"נ", "הרי", "טבל", "לפניך", "הא", "איתילידא", "ביה", "ריעותא"]
def paragraph12 : List String := ["ה\"נ", "איתילידא", "בה", "ריעותא", "סכין", "איתרעאי", "בהמה", "לא", "איתרעאי"]
def paragraph13 : List String := ["מיתיבי", "שחט", "את", "הושט", "ואח\"כ", "נשמטה", "הגרגרת", "כשרה", "נשמטה", "הגרגרת", "ואח\"כ", "שחט", "את", "הושט", "פסולה"]
def paragraph14 : List String := ["שחט", "את", "הושט", "ונמצא", "הגרגרת", "שמוטה", "ואינו", "יודע", "אם", "קודם", "שחיטה", "נשמטה", "אם", "לאחר", "שחיטה", "נשמטה", "זה", "היה", "מעשה", "ואמרו", "כל", "ספק", "בשחיטה", "פסול"]
def paragraph15 : List String := ["כל", "ספק", "בשחיטה", "לאתויי", "מאי", "לאו", "לאתויי", "כה\"ג", "לא", "לאתויי", "ספק", "שהה", "ספק", "דרס"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
def context10ap6 : List String := ["איתמר", "השוחט", "בסכין", "ונמצאת", "פגומה", "אמר", "רב", "הונא", "אפילו", "שיבר", "בה", "עצמות", "כל", "היום", "פסולה", "חיישינן", "שמא", "בעור", "נפגמה", "ורב", "חסדא", "אמר", "כשרה", "שמא", "בעצם", "נפגמה"]
def context10ap8 : List String := ["מתיב", "רבא", "לסיועיה", "לרב", "הונא", "טבל", "ועלה", "ונמצא", "עליו", "דבר", "חוצץ", "אע\"פ", "שנתעסק", "באותו", "המין", "כל", "היום", "כולו", "לא", "עלתה", "לו", "טבילה", "עד", "שיאמר", "ברי", "לי", "שלא", "היה", "עלי", "קודם", "לכן", "והא", "הכא", "דודאי", "טבל", "ספק", "הוה", "עליה", "ספק", "לא", "הוה", "עליה", "וקאתי", "ספק", "ומוציא", "מידי", "ודאי"]
def context10bp1 : List String := ["ומאי", "שנא", "התם", "איתילידא", "בה", "ריעותא", "בבהמה", "הכא", "סכין", "איתרעאי", "בהמה", "לא", "איתרעאי"]
inductive Doubt where
  | immersedPerson | knife | displacement | pause | pressure
  deriving DecidableEq
def undermines (includeTool : Bool) (x : Doubt) := includeTool || x != .knife
def validForBoth (priorPossible laterPossible : Bool) := laterPossible && !priorPossible
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context10ap6.drop 5).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-chisda» then decide ((context10ap6.drop 19).take 2 = ["ורב", "חסדא"]) else
  if p = «rava» then decide ((context10ap8.drop 0).take 2 = ["מתיב", "רבא"]) else
  false

theorem textualCase (x : Doubt) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 4 = ["העמד", "בהמה", "על", "חזקתה"] ∧
     (words.drop 8).take 3 = ["הרי", "שחוטה", "לפניך"] ∧
     (words.drop 12).take 3 = ["הרי", "טבל", "לפניך"] ∧
     (words.drop 23).take 5 = ["סכין", "איתרעאי", "בהמה", "לא", "איתרעאי"]) ∧
    (((context10bp1.drop 2).take 11 = ["התם", "איתילידא", "בה", "ריעותא", "בבהמה", "הכא", "סכין", "איתרעאי", "בהמה", "לא", "איתרעאי"]) ∧ (undermines true x ≠ undermines false x ↔ x = .knife)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (beforeCase afterCase : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 29).take 7 = ["שחט", "את", "הושט", "ואח\"כ", "נשמטה", "הגרגרת", "כשרה"] ∧
     (words.drop 36).take 7 = ["נשמטה", "הגרגרת", "ואח\"כ", "שחט", "את", "הושט", "פסולה"] ∧
     (words.drop 49).take 6 = ["ואינו", "יודע", "אם", "קודם", "שחיטה", "נשמטה"] ∧
     (words.drop 63).take 4 = ["כל", "ספק", "בשחיטה", "פסול"] ∧
     (words.drop 77).take 4 = ["ספק", "שהה", "ספק", "דרס"]) ∧
    (((context10bp1.drop 2).take 11 = ["התם", "איתילידא", "בה", "ריעותא", "בבהמה", "הכא", "סכין", "איתרעאי", "בהמה", "לא", "איתרעאי"]) ∧ ((beforeCase = true ∨ afterCase = true) → (validForBoth beforeCase afterCase = true ↔ beforeCase = false) ∧ undermines false .pause = true ∧ undermines false .pressure = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases beforeCase <;> cases afterCase <;> decide

end Talmud.LocalizingTheDoubtInSlaughter
