import VerifiedTalmud.Catalog
/-! 2b:7. In the response to Rabbi Yehuda’s baraita the proposed feminine reading makes the animal the valuation base. Compare the tenfold maxima using the two valuations. Neither maximum is assumed to be the actual sum paid. In the proposed fattening arrangement the animal was pregnant. Extend the penalty to the firstborn so that its full value goes to the priest. Isolate this payment from the calculation on the mother. -/
namespace Talmud.TheAnimalAndTheValueOfItsYoung
open Catalog

def words : List String := ["והא", "דמיו", "קתני", "תני", "דמיה", "והא", "נותן", "כל", "דמיו", "לכהן", "קתני", "ואי", "בהמה", "כהן", "מאי", "עבידתיה", "הכא", "במאי", "עסקינן", "כגון", "דיהיב", "בהמה", "מעברתא", "לפטומה", "דמיגו", "דקנסינן", "ליה", "אבהמה", "קנסינן", "ליה", "אעובר"]
def context2bp6 : List String := ["ת\"ש", "רבי", "יהודה", "אומר", "המקבל", "בהמה", "מן", "העובד", "כוכבים", "וילדה", "מעלין", "אותו", "בשויו", "ונותן", "חצי", "דמיו", "לכהן", "והנותן", "לו", "בקבלה", "אע\"פ", "שאינו", "רשאי", "קונסין", "אותו", "עד", "עשרה", "בדמיו", "ונותן", "כל", "דמיו", "לכהן", "מאי", "לאו", "אעובר", "לא", "אבהמה"]
def context2bp8 : List String := ["אמר", "רב", "אשי", "ת\"ש", "ר'", "יהודה", "מתיר", "בשבורה", "מפני", "שאינה", "יכולה", "להתרפאות", "הא", "יכולה", "להתרפאות", "אסור", "והאי", "נמי", "כיכול", "להתרפאות", "דמי", "שמע", "מינה"]


def ceilingOf (base : Nat) := 10 * base
def priestPayment (pregnant penalized : Bool) (value : Nat) :=
  if pregnant && penalized then value else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context2bp6.drop 1).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem wording (animal young : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context2bp6.drop 23).take 9 = ["קונסין", "אותו", "עד", "עשרה", "בדמיו", "ונותן", "כל", "דמיו", "לכהן"] ∧
     (words.drop 0).take 5 = ["והא", "דמיו", "קתני", "תני", "דמיה"]) ∧
    (ceilingOf animal = ceilingOf young ↔ animal = young) := by
  refine ⟨by decide, ?_⟩
  unfold ceilingOf
  omega

theorem priest (v : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context2bp8.drop 16).take 5 = ["והאי", "נמי", "כיכול", "להתרפאות", "דמי"] ∧
     (words.drop 19).take 5 = ["כגון", "דיהיב", "בהמה", "מעברתא", "לפטומה"] ∧
     (words.drop 24).take 7 = ["דמיגו", "דקנסינן", "ליה", "אבהמה", "קנסינן", "ליה", "אעובר"]) ∧
    (priestPayment true true v = v ∧ priestPayment false true v = 0 ∧ priestPayment true false v = 0) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl,rfl⟩

end Talmud.TheAnimalAndTheValueOfItsYoung
