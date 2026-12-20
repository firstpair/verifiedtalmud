import VerifiedTalmud.Catalog
/-! 50b:1, 50b:2–4, 50b:5–6, 50b:12. Represent a higher degree of severity by a larger natural number. The argument runs from the sword through strangulation to burning. No spacing of adjacent ranks is assumed. Formalize the argument from replacing a default rank by a strictly more severe one. That premise excludes the proposed opposite order and enforces a nonzero gap. The two chains have a common middle. Both upper ranks exceed the sword even at their minimum, independently of which of the two is higher. The Rabbis and Rabbi Shimon give opposite priority to the disputed pair. Compare the selection of the first candidate when its rank and its rival’s rank are exchanged. -/
namespace Talmud.ComparisonsOfSeverity
open Catalog

def paragraph1 : List String := ["הוי", "אומר", "כח", "המדיח", "וקל", "וחומר", "ומה", "חנק", "שחמור", "מסייף", "שריפה", "חמורה", "ממנו", "סייף", "הקל", "לא", "כ\"ש"]
def paragraph2 : List String := ["סקילה", "חמורה", "מחנק", "שכן", "ניתנה", "למגדף", "ולעובד", "עבודת", "כוכבים", "ומאי", "חומרא", "כדאמרן"]
def paragraph3 : List String := ["אדרבה", "חנק", "חמור", "שכן", "ניתן", "למכה", "אביו", "ואמו", "ומאי", "חומרא", "שכן", "הוקש", "כו'"]
def paragraph4 : List String := ["מדאפקיה", "רחמנא", "לארוסה", "בת", "ישראל", "מכלל", "נשואה", "בת", "ישראל", "מחנק", "לסקילה", "שמע", "מינה", "סקילה", "חמורה"]
def paragraph5 : List String := ["סקילה", "חמורה", "מסייף", "שכן", "ניתנה", "למגדף", "כו'", "אדרבה", "סייף", "חמור", "שכן", "ניתן", "לאנשי", "עיר", "הנדחת", "ומאי", "חומרא", "שכן", "ממונם", "אבד"]
def paragraph6 : List String := ["אמרת", "וכי", "איזה", "כח", "מרובה", "כח", "המדיח", "או", "כח", "הנידח", "הוי", "אומר", "כח", "המדיח", "וקל", "וחומר", "ומה", "חנק", "שחמור", "מסייף", "סקילה", "חמורה", "ממנו", "סייף", "הקל", "לא", "כ\"ש"]
def paragraph12 : List String := ["נפקא", "מינה", "למי", "שנתחייב", "שתי", "מיתות", "ב\"ד", "נידון", "בחמורה"]
def context50ap25 : List String := ["אמרת", "וכי", "איזה", "כח", "מרובה", "כח", "המדיח", "או", "כח", "הנידח"]
def context50bp11 : List String := ["מאי", "קמ\"ל", "לרבנן", "נשואה", "יצאה", "לשריפה", "ולא", "ארוסה", "לר'", "שמעון", "אחת", "ארוסה", "ואחת", "נשואה", "יצאה", "לשריפה", "וטעמא", "מאי", "משום", "דלרבנן", "סקילה", "חמורה", "לר'", "שמעון", "שריפה", "חמורה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph12

def chooseFirst (a b : Nat) := decide (b < a)
def connected (a b c : Nat) : Prop := a < b ∧ b < c

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context50bp11.drop 9).take 5 = ["שמעון", "אחת", "ארוסה", "ואחת", "נשואה"]) else
  false

theorem firstChain (sword strangling burning : Nat) :
    ((context50ap25.drop 5).take 5 = ["כח", "המדיח", "או", "כח", "הנידח"] ∧
     (words.drop 0).take 4 = ["הוי", "אומר", "כח", "המדיח"] ∧
     (words.drop 6).take 7 = ["ומה", "חנק", "שחמור", "מסייף", "שריפה", "חמורה", "ממנו"]) ∧
    (connected sword strangling burning → sword + 2 ≤ burning) := by
  refine ⟨by decide, ?_⟩
  unfold connected
  omega

theorem classification (standard special : Nat) :
    ((words.drop 17).take 3 = ["סקילה", "חמורה", "מחנק"] ∧
     (words.drop 29).take 3 = ["אדרבה", "חנק", "חמור"] ∧
     (words.drop 51).take 6 = ["מחנק", "לסקילה", "שמע", "מינה", "סקילה", "חמורה"]) ∧
    (standard < special → (¬ special < standard) ∧ special - standard ≥ 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem commonMiddle (a b c d : Nat) :
    ((words.drop 64).take 3 = ["אדרבה", "סייף", "חמור"] ∧
     (words.drop 82).take 5 = ["כח", "המדיח", "או", "כח", "הנידח"] ∧
     (words.drop 97).take 3 = ["סקילה", "חמורה", "ממנו"]) ∧
    (connected a b c → connected a b d → a < min c d) := by
  refine ⟨by decide, ?_⟩
  unfold connected
  omega

theorem twoVerdicts (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context50bp11.drop 18).take 4 = ["משום", "דלרבנן", "סקילה", "חמורה"] ∧
     (words.drop 106).take 7 = ["למי", "שנתחייב", "שתי", "מיתות", "ב\"ד", "נידון", "בחמורה"]) ∧
    (chooseFirst a b ≠ chooseFirst b a ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  simp [chooseFirst] <;> omega

end Talmud.ComparisonsOfSeverity
