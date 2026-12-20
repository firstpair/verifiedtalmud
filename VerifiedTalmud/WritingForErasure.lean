import VerifiedTalmud.Catalog
/-! 17b:1–2, 17b:6. Hold writing procedure fixed. The prescribed scroll and an erasable inscription are independent conditions. Neither a permitted surface alone nor erasable ink alone suffices. Use the aligned explanation about ruled lines. With surface and ink fixed, changing that single feature matters only after satisfying the timing and order rules in Rava’s discussion. -/
namespace Talmud.WritingForErasure
open Catalog

def paragraph1 : List String := ["הדיפתרא", "אלא", "על", "המגילה", "שנאמר", "(במדבר", "ה,", "כג)", "בספר"]
def paragraph2 : List String := ["ואינו", "כותב", "לא", "בקומוס", "ולא", "בקנקנתום", "ולא", "בכל", "דבר", "שרושם", "אלא", "בדיו", "שנאמר", "(במדבר", "ה,", "כג)", "ומחה", "כתב", "שיכול", "למחות"]
def paragraph6 : List String := ["כתבה", "איגרת", "פסולה", "בספר", "אמר", "רחמנא"]
def context17ap25 : List String := ["מתני׳", "אינו", "כותב", "לא", "על", "הלוח", "ולא", "על", "הנייר", "ולא", "על"]
def context17bp3 : List String := ["גמ׳", "אמר", "רבא", "מגילת", "סוטה", "שכתבה", "בלילה", "פסולה", "מ\"ט", "אתיא", "תורה", "תורה", "כתיב", "הכא", "(במדבר", "ה,", "ל)", "ועשה", "לה", "הכהן", "את", "כל", "התורה", "הזאת", "וכתיב", "התם", "(דברים", "יז,", "יא)", "על", "פי", "התורה", "אשר", "יורוך", "ועל", "המשפט", "מה", "משפט", "ביום", "אף", "מגילת", "סוטה", "ביום"]
def context17bp4 : List String := ["כתבה", "למפרע", "פסולה", "דכתיב", "וכתב", "את", "האלות", "האלה", "כי", "דכתיבא"]
def context17bp5 : List String := ["כתבה", "קודם", "שתקבל", "עליה", "שבועה", "פסולה", "[שנא']", "והשביע", "ואחר", "כך", "וכתב"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph6

def written (scroll erasable ruled daytime inOrder afterOath : Bool) :=
  scroll && erasable && ruled && daytime && inOrder && afterOath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context17bp3.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem materialAndInk (s e : Bool) :
    ((context17ap25.drop 1).take 10 = ["אינו", "כותב", "לא", "על", "הלוח", "ולא", "על", "הנייר", "ולא", "על"] ∧
     (words.drop 0).take 4 = ["הדיפתרא", "אלא", "על", "המגילה"] ∧
     (words.drop 25).take 4 = ["ומחה", "כתב", "שיכול", "למחות"]) ∧
    (written s e true true true true ≠ (s || e) ↔ s ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem manuscriptPreparation (d i a : Bool) :
    (inPassage «rava» = true ∧
     (context17bp4.drop 0).take 3 = ["כתבה", "למפרע", "פסולה"] ∧
     (context17bp5.drop 0).take 6 = ["כתבה", "קודם", "שתקבל", "עליה", "שבועה", "פסולה"] ∧
     (words.drop 29).take 6 = ["כתבה", "איגרת", "פסולה", "בספר", "אמר", "רחמנא"]) ∧
    (written true true true d i a ≠ written true true false d i a ↔ d = true ∧ i = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> cases a <;> decide

end Talmud.WritingForErasure
