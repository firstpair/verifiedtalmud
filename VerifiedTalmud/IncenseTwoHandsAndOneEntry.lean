import VerifiedTalmud.Catalog
/-! 47a:1–6. Separate the earlier coal pan from the supplying pan of incense. Record the individual’s two-hand quantity, zero incense taken from the coal pan, and the amount transferred into the spoon. The first component counts entrances. The second records whether unloading preserves the stated standard of dignity. Under the proposed stack arrangement setting the pan down would require the teeth. -/
namespace Talmud.IncenseTwoHandsAndOneEntry
open Catalog

def paragraph1 : List String := ["מתני׳", "הוציאו", "לו", "את", "הכף", "ואת", "המחתה", "חפן", "מלא", "חפניו", "ונתן", "לתוך", "הכף", "הגדול", "לפי", "גדלו", "והקטן", "לפי", "קטנו", "וכך", "היתה", "מדתה", "נטל", "את", "המחתה", "בימינו", "ואת", "הכף", "בשמאלו"]
def paragraph2 : List String := ["גמ׳", "מחתה", "תנא", "ליה", "נטל", "את", "המחתה", "ועלה", "לראש", "המזבח", "וחותה", "ויורד", "התם", "מחתה", "דגחלים", "והכא", "מחתה", "דקטורת", "דתניא", "הוציאו", "לו", "כף", "ריקן", "מלשכת", "הכלים", "ומחתה", "גדושה", "של", "קטורת", "מלשכת", "בית", "אבטינס"]
def paragraph3 : List String := ["חפן", "מלא", "חפניו", "ונותן", "לתוך", "הכף", "הגדול", "לפי", "גדלו", "והקטן", "לפי", "קטנו", "וכך", "היתה", "מדתה", "כף", "ביום", "הכפורים", "למה", "לי", "(ויקרא", "טז,", "יב)", "מלא", "חפניו", "והביא", "אמר", "רחמנא"]
def paragraph4 : List String := ["משום", "דלא", "אפשר", "דהיכי", "נעביד", "נעייל", "והדר", "נעייל", "הבאה", "אחת", "אמר", "רחמנא", "ולא", "שתי", "הבאות"]
def paragraph5 : List String := ["נשקליה", "לקטורת", "בחופניו", "ונחתיה", "[למחתה]", "עלה", "וליעול", "כי", "מטי", "התם", "היכי", "לעביד", "נשקליה", "בשיניה", "ונחתיה", "למחתה", "השתא", "לפני", "מלך", "בשר", "ודם", "אין", "עושין", "כן", "לפני", "מלך", "מלכי", "המלכים", "הקב\"ה", "על", "אחת", "כמה", "וכמה"]
def paragraph6 : List String := ["הלכך", "לא", "אפשר", "וכיון", "דלא", "אפשר", "עבדינן", "כדאשכחן", "בנשיאים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
inductive Route where
  | twoTrips | stack | spoon
  deriving DecidableEq
def plan : Route → Nat × Bool
  | .twoTrips => (2, true)
  | .stack => (1, false)
  | .spoon => (1, true)
def distribute (hands : Nat) := (hands, 0, hands)

theorem textualCase (a b : Nat) :
    ((words.drop 7).take 6 = ["חפן", "מלא", "חפניו", "ונתן", "לתוך", "הכף"] ∧
     (words.drop 41).take 6 = ["התם", "מחתה", "דגחלים", "והכא", "מחתה", "דקטורת"] ∧
     (words.drop 67).take 6 = ["הגדול", "לפי", "גדלו", "והקטן", "לפי", "קטנו"]) ∧
    (a < b → (distribute a).2.2 < (distribute b).2.2 ∧ (distribute a).2.1 = 0) := by
  refine ⟨by decide, ?_⟩
  simp [distribute]

theorem consequence (r : Route) :
    ((words.drop 97).take 4 = ["הבאה", "אחת", "אמר", "רחמנא"] ∧
     (words.drop 116).take 2 = ["נשקליה", "בשיניה"] ∧
     (words.drop 143).take 3 = ["עבדינן", "כדאשכחן", "בנשיאים"]) ∧
    (plan r = (1, true) ↔ r = .spoon) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.IncenseTwoHandsAndOneEntry
