import VerifiedTalmud.Catalog
/-! 25a:14–16. He may atone with it or with its offspring. The flags say a reservation takes effect and that the fetus counts as its mother’s thigh. He holds that a reservation is effective and that a fetus is not part of its mother, so it is like setting aside two sin offerings as a safeguard. If either premise failed there would be only one. -/
namespace Talmud.PregnantSinOffering
open Catalog

def paragraph14 : List String := ["גמ׳", "א\"ר", "יוחנן", "הפריש", "חטאת", "מעוברת", "וילדה", "רצה", "בה", "מתכפר", "רצה", "בולדה", "מתכפר"]
def paragraph15 : List String := ["מ\"ט", "קסבר", "ר'", "יוחנן", "אם", "שיירו", "משוייר"]
def paragraph16 : List String := ["עובר", "לאו", "ירך", "אמו", "הוא", "דהוה", "ליה", "כמפריש", "שתי", "חטאות", "לאחריות", "רצה", "מתכפר", "בה", "רצה", "מתכפר", "בחבירתה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev twoSinOfferings (reservationHolds fetusIsThigh : Bool) : Bool := reservationHolds && !fetusIsThigh

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["יוחנן", "הפריש", "חטאת"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 6 = ["רצה", "בה", "מתכפר", "רצה", "בולדה", "מתכפר"]) ∧
    (twoSinOfferings true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 5 = ["עובר", "לאו", "ירך", "אמו", "הוא"]) ∧
    (twoSinOfferings r true = false ∧ twoSinOfferings false f = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

end Talmud.PregnantSinOffering
