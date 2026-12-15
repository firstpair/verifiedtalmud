import VerifiedTalmud.Catalog
/-! 17a:11–14. Assume eligible cooks and an owner lacking an eruv. Transfer removes the original ownership condition. Under the resolved flour restriction the same prospective rule holds for both possible answers about the finished bread. -/
namespace Talmud.FlourTransferAndTheOpenQuestion
open Catalog

def paragraph11 : List String := ["איבעיא", "להו", "מי", "שלא", "הניח", "עירובי", "תבשילין", "הוא", "נאסר", "וקמחו", "נאסר", "או", "דלמא", "הוא", "נאסר", "ואין", "קמחו", "נאסר"]
def paragraph12 : List String := ["למאי", "נפקא", "מינה", "לאקנויי", "קמחו", "לאחרים", "אי", "אמרת", "הוא", "נאסר", "וקמחו", "נאסר", "צריך", "לאקנויי", "קמחו", "לאחרים", "ואי", "אמרת", "הוא", "נאסר", "ואין", "קמחו", "נאסר", "לא", "צריך", "לאקנויי", "קמחו", "לאחרים", "מאי"]
def paragraph13 : List String := ["תא", "שמע", "מי", "שלא", "הניח", "עירובי", "תבשילין", "הרי", "זה", "לא", "יאפה", "ולא", "יבשל", "ולא", "יטמין", "לא", "לו", "ולא", "לאחרים", "ולא", "אחרים", "אופין", "ומבשלין", "לו", "כיצד", "הוא", "עושה", "מקנה", "קמחו", "לאחרים", "ואופין", "לו", "ומבשלין", "לו", "ש\"מ", "הוא", "נאסר", "וקמחו", "נאסר", "ש\"מ"]
def paragraph14 : List String := ["איבעיא", "להו", "עבר", "ואפה", "מאי", "ת\"ש", "מי", "שלא", "הניח", "עירובי", "תבשילין", "כיצד", "הוא", "עושה", "מקנה", "קמחו", "לאחרים", "ואחרים", "אופין", "לו", "ומבשלין", "לו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev othersBake (flourBound transferred : Bool) := !flourBound || transferred
abbrev rulings (transferred afterAllowed : Bool) := (othersBake true transferred, afterAllowed)

theorem textualCase (t : Bool) :
    ((words.drop 7).take 11 = ["הוא", "נאסר", "וקמחו", "נאסר", "או", "דלמא", "הוא", "נאסר", "ואין", "קמחו", "נאסר"] ∧
     (words.drop 30).take 4 = ["צריך", "לאקנויי", "קמחו", "לאחרים"]) ∧
    (othersBake true t ≠ othersBake false t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    ((words.drop 74).take 7 = ["מקנה", "קמחו", "לאחרים", "ואופין", "לו", "ומבשלין", "לו"] ∧
     (words.drop 81).take 5 = ["ש\"מ", "הוא", "נאסר", "וקמחו", "נאסר"] ∧
     (words.drop 89).take 3 = ["עבר", "ואפה", "מאי"]) ∧
    (rulings true a = (true,a) ∧ rulings false a = (false,a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FlourTransferAndTheOpenQuestion
