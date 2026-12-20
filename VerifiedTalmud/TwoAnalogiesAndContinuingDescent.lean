import VerifiedTalmud.Catalog
/-! 51a:12, 51a:16–17, 51a:18–19. In the chain transmitted by Rava from Rav Yitzḥak bar Avudimi treat extension to the relationship and assignment of the consequence as separate steps. Compare a completed derivation with one that has only its first step. Hold the other conditions of the case fixed. Contrast a requirement of current status with one of priestly descent, the distinction behind the suggested exception for someone already disqualified. The example of a marriage to a Levite or Israelite distinguishes present eating rights from descent. Even changing that eligibility does not alter a descent-based test. -/
namespace Talmud.TwoAnalogiesAndContinuingDescent
open Catalog

def paragraph12 : List String := ["אתיא", "זמה", "זמה"]
def paragraph16 : List String := ["סד\"א", "(ויקרא", "כא,", "ט)", "כי", "תחל", "לזנות", "אמר", "רחמנא", "הני", "מילי", "היכא", "דקא", "מתחלא", "השתא", "אבל", "הא", "כיון", "דקא", "מתחלא", "וקיימא", "מעיקרא"]
def paragraph17 : List String := ["דאמר", "מר", "(ויקרא", "כב,", "יב)", "ובת", "כהן", "כי", "תהיה", "לאיש", "זר", "כיון", "שנבעלה", "לפסול", "לה", "פסלה"]
def paragraph18 : List String := ["ללוי", "וישראל", "נמי", "(ויקרא", "כב,", "יג)", "ושבה", "אל", "בית", "אביה", "כנעוריה", "מכלל", "דכי", "איתיה", "גביה", "לא", "אכלה"]
def paragraph19 : List String := ["אימא", "לא", "תידון", "בשריפה", "קמ\"ל"]
def context51ap11 : List String := ["דאמר", "רבא", "אמר", "לי", "רב", "יצחק", "בר", "אבודימי", "אתיא", "הנה", "הנה"]
def context51ap13 : List String := ["איצטריך", "סד\"א", "קרא", "לאפוקי", "מדרבא", "מדגלי", "רחמנא", "בבת", "כהן", "ולא", "בבת", "ישראל", "קמ\"ל"]
def context51ap14 : List String := ["בת", "כהן", "אין", "לי", "אלא", "שניסת", "לכהן", "ניסת", "ללוי", "לישראל", "ולעובד", "כוכבים", "ולחלל", "לנתין", "ולממזר", "מניין", "תלמוד", "לומר", "בת", "איש", "כהן", "אף", "על", "פי", "שאינה", "כהנת"]
def words : List String := paragraph12 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19

def chain (first second : Bool) := first && second
def withinRule (descent status requireStatus : Bool) :=
  descent && (!requireStatus || status)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context51ap11.drop 0).take 2 = ["דאמר", "רבא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((context51ap11.drop 4).take 4 = ["רב", "יצחק", "בר", "אבודימי"]) else
  false

theorem secondLink (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (context51ap11.drop 8).take 3 = ["אתיא", "הנה", "הנה"] ∧
     (context51ap13.drop 5).take 7 = ["מדגלי", "רחמנא", "בבת", "כהן", "ולא", "בבת", "ישראל"] ∧
     (words.drop 0).take 3 = ["אתיא", "זמה", "זמה"]) ∧
    (chain a b ≠ a ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem existingLoss (d s : Bool) :
    ((context51ap14.drop 18).take 8 = ["בת", "איש", "כהן", "אף", "על", "פי", "שאינה", "כהנת"] ∧
     (words.drop 18).take 7 = ["אבל", "הא", "כיון", "דקא", "מתחלא", "וקיימא", "מעיקרא"] ∧
     (words.drop 36).take 5 = ["כיון", "שנבעלה", "לפסול", "לה", "פסלה"]) ∧
    (withinRule d s true ≠ withinRule d s false ↔ d = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem returnHome (d : Bool) :
    ((context51ap14.drop 18).take 8 = ["בת", "איש", "כהן", "אף", "על", "פי", "שאינה", "כהנת"] ∧
     (words.drop 47).take 5 = ["ושבה", "אל", "בית", "אביה", "כנעוריה"] ∧
     (words.drop 58).take 5 = ["אימא", "לא", "תידון", "בשריפה", "קמ\"ל"]) ∧
    (withinRule d false false = withinRule d true false ∧ (withinRule d false false = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoAnalogiesAndContinuingDescent
