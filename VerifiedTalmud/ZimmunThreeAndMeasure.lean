import VerifiedTalmud.Catalog
/-! 45a:4–5. Count each participant at most once toward the three who ate together. Let o and e be the olive and egg measures on one scale, with the olive smaller. An amount x counts once it reaches the stated measure. -/
namespace Talmud.ZimmunThreeAndMeasure
open Catalog

def paragraph4 : List String := ["מתני׳", "שלשה", "שאכלו", "כאחת", "חייבין", "לזמן", "אכל", "דמאי", "ומעשר", "ראשון", "שנטלה", "תרומתו", "מעשר", "שני", "והקדש", "שנפדו", "והשמש", "שאכל", "כזית", "והכותי", "מזמנין", "עליו"]
def paragraph5 : List String := ["אכל", "טבל", "ומעשר", "ראשון", "שלא", "נטלה", "תרומתו", "ומעשר", "שני", "והקדש", "שלא", "נפדו", "והשמש", "שאכל", "פחות", "מכזית", "והנכרי", "אין", "מזמנין", "עליו", "נשים", "ועבדים", "וקטנים", "אין", "מזמנין", "עליהן", "עד", "כמה", "מזמנין", "עד", "כזית", "ר'", "יהודה", "אומר", "עד", "כביצה:"]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 54).take 4 = ["יהודה", "אומר", "עד", "כביצה:"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 5 = ["שלשה", "שאכלו", "כאחת", "חייבין", "לזמן"]) ∧
    (a + b + c = 3 → a ≤ 1 → b ≤ 1 → c ≤ 1 → a = 1 ∧ b = 1 ∧ c = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o e x : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 5 = ["עד", "כמה", "מזמנין", "עד", "כזית"] ∧
     (words.drop 54).take 4 = ["יהודה", "אומר", "עד", "כביצה:"]) ∧
    (o < e → (o ≤ x ∧ x < e ↔ o ≤ x ∧ ¬ e ≤ x)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ZimmunThreeAndMeasure
