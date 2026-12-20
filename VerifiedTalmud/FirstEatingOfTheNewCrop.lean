import VerifiedTalmud.Catalog
/-! 37b:14. With demand fixed, the offering changes actual consumption only when the prohibition already applies. The continuation gives the order of offering and eating. Before the offering, no need for grain under an inactive rule predicts the same abstention as demand under an active rule. Once the offering has occurred, the same demand yields the same result on both accounts. -/
namespace Talmud.FirstEatingOfTheNewCrop
open Catalog

def words : List String := ["בשלמא", "למ\"ד", "מושב", "כל", "מקום", "שאתם", "יושבים", "משמע", "היינו", "דכתיב", "(יהושע", "ה,", "יא)", "ויאכלו", "מעבור", "הארץ", "ממחרת", "הפסח", "ממחרת", "הפסח", "אכול", "מעיקרא", "לא", "אכול", "אלמא"]
def context38ap1 : List String := ["אקרוב", "עומר", "והדר", "אכול"]
def context38ap2 : List String := ["אלא", "למ\"ד", "לאחר", "ירושה", "וישיבה", "ניכול", "לאלתר", "לא", "הוו", "צריכי"]


def eats (needsGrain ruleActive offered : Bool) :=
  needsGrain && (!ruleActive || offered)

theorem sequence (r : Bool) :
    ((context38ap1.drop 0).take 4 = ["אקרוב", "עומר", "והדר", "אכול"] ∧
     (words.drop 2).take 6 = ["מושב", "כל", "מקום", "שאתם", "יושבים", "משמע"] ∧
     (words.drop 18).take 7 = ["ממחרת", "הפסח", "אכול", "מעיקרא", "לא", "אכול", "אלמא"]) ∧
    (eats true r false ≠ eats true r true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem alternative (n : Bool) :
    ((context38ap1.drop 0).take 4 = ["אקרוב", "עומר", "והדר", "אכול"] ∧
     (context38ap2.drop 5).take 5 = ["ניכול", "לאלתר", "לא", "הוו", "צריכי"] ∧
     (words.drop 13).take 5 = ["ויאכלו", "מעבור", "הארץ", "ממחרת", "הפסח"]) ∧
    (eats false false false = eats true true false ∧ eats n true true = eats n false true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FirstEatingOfTheNewCrop
