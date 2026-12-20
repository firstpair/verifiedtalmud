import VerifiedTalmud.Catalog
/-! 23b:1–2, 23b:6, 23b:17. Count altar designation and forbidden fat independently. The inclusion makes impurity an additional restriction even if both other reasons already apply. Use the passage’s ordering of the penalties. The explicit rule admitting a new restriction makes a difference precisely when the new prohibition is lighter, as in misuse on top of forbidden fat. Compare the adjacent ox case. Both animals can return to pasture before the act. Afterwards the heifer has served its original purpose of addressing doubt and must be buried, while benefit from the ox is permitted in the stated comparison. -/
namespace Talmud.SacrificialOverlapAndTheHeifer
open Catalog

def paragraph1 : List String := ["דתניא", "(ויקרא", "ז,", "כ)", "אשר", "לה'", "לרבות", "את", "האימורין"]
def paragraph2 : List String := ["ואימורין", "קאי", "עלייהו", "באיסור", "עולין", "וחלב", "קאי", "עלייהו", "באיסור", "כרת", "וקאתי", "איסור", "טומאה", "חייל", "עליה"]
def paragraph6 : List String := ["ומעילה", "איסור", "מיתה", "וקא", "חייל", "על", "איסור", "חלב", "דאיסור", "כרת", "הוא", "ש\"מ", "בקדשים", "גלי", "קרא"]
def paragraph17 : List String := ["עגלה", "ערופה", "אינו", "כן", "עד", "שלא", "נערפה", "תצא", "ותרעה", "בעדר", "משנערפה", "תקבר", "במקומה", "שעל", "ספק", "באה", "מתחלה", "כיפרה", "ספקה", "והלכה", "לה:"]
def context23ap18 : List String := ["אלא", "בקדשים", "גלי", "רחמנא", "דאתי", "איסור", "חל", "על", "איסור"]
def context23bp5 : List String := ["דתניא", "רבי", "אומר", "(ויקרא", "ג,", "טז)", "כל", "חלב", "לה'", "לרבות", "אימורי", "קדשים", "קלים", "למעילה"]
def context23bp4 : List String := ["דהא", "איסור", "מעילה", "קל", "הוא", "מיתה", "ואיסור", "קדשים", "איסור", "חמור", "כרת", "ואתי", "איסור", "מיתה", "חייל", "על", "איסור", "כרת"]
def context23bp16 : List String := ["שור", "הנסקל", "אינו", "כן", "עד", "שלא", "נסקל", "יצא", "וירעה", "בעדר", "משנסקל", "מותר", "בהנאה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph6 ++ paragraph17

def layers (altar fat impure : Bool) :=
  altar.toNat + fat.toNat + impure.toNat
def added (explicit lighter : Bool) := explicit || !lighter
def freeUse (heifer completed : Bool) := !(heifer && completed)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context23bp5.drop 0).take 3 = ["דתניא", "רבי", "אומר"]) else
  false

theorem portions (a f : Bool) :
    ((context23ap18.drop 1).take 8 = ["בקדשים", "גלי", "רחמנא", "דאתי", "איסור", "חל", "על", "איסור"] ∧
     (words.drop 4).take 5 = ["אשר", "לה'", "לרבות", "את", "האימורין"] ∧
     (words.drop 19).take 5 = ["וקאתי", "איסור", "טומאה", "חייל", "עליה"]) ∧
    (layers a f true = layers a f false + 1 ∧ (layers a f true = 3 ↔ a = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

theorem lighter (l : Bool) :
    (inPassage «rabi» = true ∧
     (context23bp4.drop 1).take 5 = ["איסור", "מעילה", "קל", "הוא", "מיתה"] ∧
     (words.drop 24).take 11 = ["ומעילה", "איסור", "מיתה", "וקא", "חייל", "על", "איסור", "חלב", "דאיסור", "כרת", "הוא"]) ∧
    (added true l ≠ added false l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem completed (c : Bool) :
    ((context23bp16.drop 10).take 3 = ["משנסקל", "מותר", "בהנאה"] ∧
     (words.drop 43).take 6 = ["עד", "שלא", "נערפה", "תצא", "ותרעה", "בעדר"] ∧
     (words.drop 49).take 3 = ["משנערפה", "תקבר", "במקומה"] ∧
     (words.drop 56).take 2 = ["כיפרה", "ספקה"]) ∧
    (freeUse true c ≠ freeUse false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SacrificialOverlapAndTheHeifer
