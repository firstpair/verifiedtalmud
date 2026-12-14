import VerifiedTalmud.Catalog
/-! 30b:15–16. A true flag marks a donkey whose gear is overturned. A donkey merely grazing by the road is the false case. Assume a laborer’s wage for the time is at most the sela he claims. He receives that wage. -/
namespace Talmud.LostAnimalSigns
open Catalog

def paragraph15 : List String := ["מתני׳", "אי", "זו", "היא", "אבידה", "מצא", "חמור", "או", "פרה", "רועין", "בדרך", "אין", "זו", "אבידה", "חמור", "וכליו", "הפוכין", "פרה", "רצה", "בין", "הכרמים", "הרי", "זו", "אבידה", "החזירה", "וברחה", "החזירה", "וברחה", "אפי'", "ארבעה", "וחמשה", "פעמים", "חייב", "להחזירה", "שנאמר", "(דברים", "כב,", "א)", "השב", "תשיבם"]
def paragraph16 : List String := ["היה", "בטל", "מסלע", "לא", "יאמר", "לו", "תן", "לי", "סלע", "אלא", "נותן", "לו", "שכרו", "כפועל", "אם", "יש", "שם", "בית", "דין", "מתנה", "בפני", "ב\"ד", "אם", "אין", "שם", "ב\"ד", "בפני", "מי", "יתנה", "שלו", "קודם:"]

def words : List String := paragraph15 ++ paragraph16
abbrev lost (gearOverturned : Bool) := gearOverturned
abbrev paid (sela wage : Nat) := min sela wage

theorem textualCase (g : Bool) :
    ((words.drop 14).take 3 = ["חמור", "וכליו", "הפוכין"]) ∧
    (lost g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s w : Nat) :
    ((words.drop 40).take 14 = ["היה", "בטל", "מסלע", "לא", "יאמר", "לו", "תן", "לי", "סלע", "אלא", "נותן", "לו", "שכרו", "כפועל"]) ∧
    (w ≤ s → paid s w = w) := by
  refine ⟨by decide, ?_⟩
  unfold paid
  omega

end Talmud.LostAnimalSigns
