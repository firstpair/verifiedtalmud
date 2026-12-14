import VerifiedTalmud.Catalog
/-! 30b:6–7. Count in half-zuz units. Two units make one zuz. Do not count the contemplated further acquisition as another payment. Assume each payment equaled the same quoted price, expressed in any common unit. -/
namespace Talmud.YishmaelRepeatedPayment
open Catalog

def paragraph6 : List String := ["רבי", "ישמעאל", "ברבי", "יוסי", "הוה", "קאזיל", "באורחא", "פגע", "ביה", "ההוא", "גברא", "הוה", "דרי", "פתכא", "דאופי", "אותבינהו", "וקא", "מיתפח", "א\"ל", "דלי", "לי", "אמר", "ליה", "כמה", "שוין", "א\"ל", "פלגא", "דזוזא", "יהיב", "ליה", "פלגא", "דזוזא", "ואפקרה"]
def paragraph7 : List String := ["הדר", "זכה", "בהו", "הדר", "יהיב", "ליה", "פלגא", "דזוזא", "ואפקרה", "חזייה", "דהוה", "קא", "בעי", "למיהדר", "למזכיה", "בהו", "א\"ל", "לכולי", "עלמא", "אפקרנהו", "ולך", "לא", "אפקרנהו"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 1).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (first second : Nat) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 28).take 5 = ["יהיב", "ליה", "פלגא", "דזוזא", "ואפקרה"] ∧
     (words.drop 36).take 6 = ["הדר", "יהיב", "ליה", "פלגא", "דזוזא", "ואפקרה"]) ∧
    (first = 1 → second = 1 → first + second = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (price first second : Nat) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 23).take 5 = ["כמה", "שוין", "א\"ל", "פלגא", "דזוזא"]) ∧
    (first = price → second = price → first+second-price = price) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YishmaelRepeatedPayment
