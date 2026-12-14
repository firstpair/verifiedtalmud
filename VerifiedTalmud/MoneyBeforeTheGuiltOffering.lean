import VerifiedTalmud.Catalog
/-! 111a:11–14. The first flag records that the money was given first, the second that the offering was brought. He derives it from “whereby atonement shall be made”, since before the money is returned the offering has not yet atoned. -/
namespace Talmud.MoneyBeforeTheGuiltOffering
open Catalog

def paragraph11 : List String := ["שהמביא", "גזילו", "עד", "שלא", "הביא", "אשמו", "[וכו']:", "מנהני", "מילי", "אמר", "רבא", "דאמר", "קרא", "(במדבר", "ה,", "ח)", "האשם", "המושב", "לה'", "לכהן", "מלבד", "איל", "הכפורים", "אשר", "יכפר", "בו", "מכלל", "דכסף", "ברישא"]
def paragraph12 : List String := ["אמר", "ההוא", "מרבנן", "לרבא", "אלא", "מעתה", "(במדבר", "כח,", "כג)", "מלבד", "עולת", "הבקר", "הכי", "נמי", "מכלל", "דמוספין", "ברישא"]
def paragraph13 : List String := ["והתניא", "מנין", "שלא", "יהא", "דבר", "קודם", "לתמיד", "של", "שחר", "תלמוד", "לומר", "(ויקרא", "ו,", "ה)", "וערך", "עליה", "העולה", "ואמר", "רבא", "העולה", "עולה", "ראשונה"]
def paragraph14 : List String := ["אמר", "ליה", "אנא", "(במדבר", "ה,", "ח)", "מאשר", "יכפר", "בו", "נפקא", "ליה", "ועדיין", "לא", "כיפר:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev fulfilled (moneyFirst offeringBrought : Bool) := moneyFirst && offeringBrought

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 3 = ["אמר", "רבא", "דאמר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 26).take 3 = ["מכלל", "דכסף", "ברישא"]) ∧
    (fulfilled true true = true ∧ fulfilled false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 77).take 4 = ["נפקא", "ליה", "ועדיין", "לא"]) ∧
    (fulfilled m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MoneyBeforeTheGuiltOffering
