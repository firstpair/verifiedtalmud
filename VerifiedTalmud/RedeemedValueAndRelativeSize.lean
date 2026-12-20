import VerifiedTalmud.Catalog
/-! 108b:8, 108b:20. In the example of the cross-species question hold total value to the price of two equal rams and use positive prices. This illustrates the first report alone. Rabbi Yehuda HaNasi objects, and the Sages’ position has two transmissions. Formalize Shmuel’s answer as a possibility test. With three distinct sizes the middle animal is generous relative to the smallest even though it is not the largest. This is not a declaration that two animals are consecrated. -/
namespace Talmud.RedeemedValueAndRelativeSize
open Catalog

def paragraph8 : List String := ["איבעיא", "להו", "ממינא", "למינא", "מאי"]
def paragraph20 : List String := ["גמ׳", "אלמא", "מקדיש", "בעין", "יפה", "מקדיש", "אימא", "סיפא", "בינוני", "שבהן", "הקדש", "אלמא", "מקדיש", "בעין", "רעה", "מקדיש"]
def context108bp9 : List String := ["תא", "שמע", "שור", "זה", "עולה", "ונסתאב", "לא", "יביא", "בדמיו", "איל", "אבל", "מביא", "בדמיו", "שני", "אילים", "ורבי", "אוסר", "לפי", "שאין", "בילה", "שמע", "מינה"]
def context108bp11 : List String := ["תרי", "תנאי", "ואליבא", "דרבנן:"]
def context108bp21 : List String := ["אמר", "שמואל", "חוששין", "אף", "לבינוני", "דלגבי", "קטן", "עין", "יפה", "הוא"]
def context108bp19 : List String := ["מתני׳", "האומר", "אחד", "מכבשי", "הקדש", "ואחד", "משורי", "הקדש", "והיו", "לו", "שנים", "הגדול", "שבהן", "הקדש", "שלשה", "בינוני", "שבהם", "הקדש", "פירשתי", "ואיני", "יודע", "מה", "שפירשתי", "או", "שאמר", "לי", "אבא", "ואיני", "יודע", "מה", "הגדול", "שבהן", "הקדש:"]
def words : List String := paragraph8 ++ paragraph20

def comparableValue (price quantity required : Nat) := required ≤ price * quantity
def largerThanSome (candidate : Nat) (choices : List Nat) :=
  ∃ other ∈ choices, other < candidate

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context108bp9.drop 15).take 2 = ["ורבי", "אוסר"]) else
  if p = «shmuel-(amora)» then decide ((context108bp21.drop 0).take 5 = ["אמר", "שמואל", "חוששין", "אף", "לבינוני"]) else
  false

theorem acrossKinds (price : Nat) :
    (inPassage «rabi» = true ∧
     (context108bp9.drop 6).take 9 = ["לא", "יביא", "בדמיו", "איל", "אבל", "מביא", "בדמיו", "שני", "אילים"] ∧
     (context108bp11.drop 0).take 4 = ["תרי", "תנאי", "ואליבא", "דרבנן:"] ∧
     (words.drop 2).take 3 = ["ממינא", "למינא", "מאי"]) ∧
    (0 < price → ¬comparableValue price 1 (price*2) ∧ comparableValue price 2 (price*2)) := by
  refine ⟨by decide, ?_⟩
  unfold comparableValue
  omega

theorem middle (a b c : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (context108bp19.drop 11).take 3 = ["הגדול", "שבהן", "הקדש"] ∧
     (words.drop 13).take 8 = ["בינוני", "שבהן", "הקדש", "אלמא", "מקדיש", "בעין", "רעה", "מקדיש"]) ∧
    (a < b → b < c → largerThanSome b [a,b,c] ∧ ¬largerThanSome a [a,b,c] ∧ b ≠ c) := by
  refine ⟨by decide, ?_⟩
  simp [largerThanSome]
  intros <;> omega

end Talmud.RedeemedValueAndRelativeSize
