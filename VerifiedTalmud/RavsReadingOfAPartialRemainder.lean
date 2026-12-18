import VerifiedTalmud.Catalog
/-! 26a:4–5. The aligned discussion identifies Rav. Classify the damaged part as impure versus lost or burned. Count usable portions without imposing a new minimum measure. Rav cites impurity following the opening wording. In this remainder argument the same significance attaches to what survives loss or burning. Set aside independent grounds of acceptance. -/
namespace Talmud.RavsReadingOfAPartialRemainder
open Catalog

def paragraph4 : List String := ["קא", "סלקא", "דעתך", "נטמא", "אין", "אבוד", "ושרוף", "לא", "מאי", "קסבר", "אי", "קסבר", "שיורא", "מילתא", "היא", "אפילו", "אבוד", "ושרוף", "נמי", "אי", "קסבר", "שיורא", "לאו", "מילתא", "היא", "ונטמא", "מאי", "טעמא", "דמרצה", "ציץ", "אי", "הכי", "כל", "שיריה", "נמי"]
def paragraph5 : List String := ["לעולם", "קסבר", "שיורא", "מילתא", "היא", "ונטמא", "והוא", "הדין", "לאבוד", "ושרוף", "והאי", "דקאמר", "נטמא", "רישייהו", "נקט"]

def words : List String := paragraph4 ++ paragraph5
abbrev initial1526 (impure : Bool) (usable : Nat) := impure && decide (0 < usable)
abbrev final1526 (usable : Nat) := decide (0 < usable)
def inPassage (p : Person) : Bool := [«rav»].contains p

theorem textualCase (i : Bool) (n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 8 = ["קא", "סלקא", "דעתך", "נטמא", "אין", "אבוד", "ושרוף", "לא"] ∧
     (words.drop 15).take 4 = ["אפילו", "אבוד", "ושרוף", "נמי"]) ∧
    (initial1526 i n ≠ final1526 n ↔ i = false ∧ 0 < n) := by
  refine ⟨by decide, ?_⟩
  cases i <;> simp [initial1526, final1526] <;> omega

theorem consequence (n lost : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 35).take 10 = ["לעולם", "קסבר", "שיורא", "מילתא", "היא", "ונטמא", "והוא", "הדין", "לאבוד", "ושרוף"]) ∧
    (final1526 (n - lost) = true ↔ lost < n) := by
  refine ⟨by decide, ?_⟩
  simp [final1526] <;> omega

end Talmud.RavsReadingOfAPartialRemainder
