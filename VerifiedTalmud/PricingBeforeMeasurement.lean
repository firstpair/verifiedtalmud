import VerifiedTalmud.Catalog
/-! 71a:5. Use distinct times for fixing the price and measuring. Record the mishnah’s outcomes independently of Ameimar and Rav Ashi’s later discussion of acquisition by pulling. Rav Ashi next cites Rav’s instruction about taking payment before measuring. For the price condition itself, moving its time earlier preserves the strict order. Do not identify pricing with payment. -/
namespace Talmud.PricingBeforeMeasurement
open Catalog

def words : List String := ["מתני׳", "המוכר", "יינו", "לעובד", "כוכבים", "פסק", "עד", "שלא", "מדד", "דמיו", "מותרין", "מדד", "עד", "שלא", "פסק", "דמיו", "אסורין:"]
def context71ap6 : List String := ["גמ׳", "אמר", "אמימר", "משיכה", "בעובד", "כוכבים", "קונה", "תדע", "דהני", "פרסאי", "משדרי", "פרדשני", "להדדי", "ולא", "הדרי", "בהו", "רב", "אשי", "אמר", "לעולם", "אימא", "לך", "משיכה", "בעובד", "כוכבים", "אינה", "קונה", "והאי", "דלא", "הדרי", "בהו", "דרמות", "רוחא", "הוא", "דנקיטא", "להו"]
def context71ap7 : List String := ["אמר", "רב", "אשי", "מנא", "אמינא", "לה", "מדאמר", "להו", "רב", "להנהו", "סבויתא", "כי", "כייליתו", "חמרא", "לעובדי", "כוכבים", "שקלו", "זוזי", "מינייהו", "והדר", "כיילן", "להו", "ואי", "לא", "נקיטו", "בהדייהו", "זוזי", "אוזיפונהו", "והדר", "שקילו", "מינייהו", "כי", "היכי", "דתיהוי", "הלואה", "גבייהו", "דאי", "לא", "עבדיתו", "הכי", "כי", "קא", "הוי", "יין", "נסך", "ברשותייכו", "קא", "הוי", "וכי", "שקילתו", "דמי", "יין", "נסך", "קא", "שקילתו", "ואי", "ס\"ד", "משיכה", "בעובד", "כוכבים", "קונה"]


def permitted (price measure : Nat) := decide (price < measure)

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((context71ap6.drop 1).take 2 = ["אמר", "אמימר"]) else
  if p = «rav-ashi» then decide ((context71ap6.drop 16).take 2 = ["רב", "אשי"]) else
  if p = «rav» then decide ((context71ap7.drop 7).take 4 = ["להו", "רב", "להנהו", "סבויתא"]) else
  false

theorem chronology (p m : Nat) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 6 = ["פסק", "עד", "שלא", "מדד", "דמיו", "מותרין"] ∧
     (words.drop 11).take 6 = ["מדד", "עד", "שלא", "פסק", "דמיו", "אסורין:"]) ∧
    (p ≠ m → (permitted p m = true ↔ permitted m p = false)) := by
  refine ⟨by decide, ?_⟩
  simp [permitted] <;> omega

theorem earlier (q p m : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["פסק", "עד", "שלא", "מדד"]) ∧
    (q ≤ p → permitted p m = true → permitted q m = true) := by
  refine ⟨by decide, ?_⟩
  simp [permitted] <;> omega

end Talmud.PricingBeforeMeasurement
