import VerifiedTalmud.Catalog
/-! 46b:4–5. The flag says it was separated from dough. From flour it is not ḥalla, and in the priest’s hands it is robbery and must be returned. Five quarters (of a kav) of flour is the amount liable to ḥalla. A priest with less, who adds this flour, reaches the measure and may eat his dough untithed. -/
namespace Talmud.HallaSeparatedFromFlour
open Catalog

def paragraph4 : List String := ["מתיב", "רבינא", "המפריש", "חלתו", "קמח", "אינו", "חלה", "וגזל", "ביד", "כהן", "ואמאי", "גזל", "ביד", "כהן", "נימא", "אדם", "יודע", "שאין", "מפרישים", "חלה", "קמח", "ונתן", "לשם", "מתנה"]
def paragraph5 : List String := ["שאני", "התם", "דנפיק", "חורבה", "מינה", "זימנין", "דאית", "ליה", "לכהן", "פחות", "מחמש", "רבעים", "קמח", "והאי", "אליש", "ליה", "בהדי", "הדדי", "וקסבר", "נתקנה", "עיסתו", "ואתי", "למיכלה", "בטיבלה"]

def words : List String := paragraph4 ++ paragraph5
abbrev isHalla (fromDough : Bool) : Bool := fromDough
abbrev quartersNeeded : Nat := 5
abbrev doughLiable (priestQuarters addedQuarters : Nat) : Bool := decide (quartersNeeded ≤ priestQuarters + addedQuarters)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 8 = ["המפריש", "חלתו", "קמח", "אינו", "חלה", "וגזל", "ביד", "כהן"]) ∧
    (isHalla false = false ∧ doughLiable 3 2 = true ∧ doughLiable 3 1 = false ∧ isHalla d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 29).take 8 = ["זימנין", "דאית", "ליה", "לכהן", "פחות", "מחמש", "רבעים", "קמח"]) ∧
    (quartersNeeded = 5 ∧ doughLiable 4 1 = true ∧ doughLiable 4 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HallaSeparatedFromFlour
