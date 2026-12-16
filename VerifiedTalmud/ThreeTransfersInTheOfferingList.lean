import VerifiedTalmud.Catalog
/-! 83a:4–6. The sin offering supplies a two word predicate and the guilt offering a five word predicate. Compare each exemplar to the words after the generalization. The entire seven word predicate recurs, including its negative clause. The generalization stops at its end. -/
namespace Talmud.ThreeTransfersInTheOfferingList
open Catalog

def paragraph4 : List String := ["חטאת", "מה", "חטאת", "מקדשה", "בבלוע", "אף", "כל", "מקדשה", "בבלוע"]
def paragraph5 : List String := ["אשם", "מה", "אשם", "אין", "שפיר", "ושליא", "קדוש", "בו", "אף", "כל", "אין", "שפיר", "ושליא", "קדוש", "בו", "קסבר", "ולדות", "קדשים", "בהוייתן", "הן", "קדושים", "ודנין", "אפשר", "משאי", "אפשר"]
def paragraph6 : List String := ["מלואים", "מה", "מלואים", "מותריהן", "בשריפה", "ואין", "בעלי", "חיים", "מותריהן", "בשריפה", "אף", "כל", "מותריהן", "בשריפה", "ואין", "בעלי", "חיים", "מותריהן", "בשריפה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev exemplar112 (p : List String) (n : Nat) := (p.drop 3).take n
abbrev extension112 (p : List String) (n : Nat) := (p.drop (5+n)).take n

theorem textualCase  :
    ((words.drop 0).take 9 = ["חטאת", "מה", "חטאת", "מקדשה", "בבלוע", "אף", "כל", "מקדשה", "בבלוע"] ∧
     (words.drop 9).take 15 = ["אשם", "מה", "אשם", "אין", "שפיר", "ושליא", "קדוש", "בו", "אף", "כל", "אין", "שפיר", "ושליא", "קדוש", "בו"]) ∧
    (exemplar112 paragraph4 2 = extension112 paragraph4 2 ∧ exemplar112 paragraph5 5 = extension112 paragraph5 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 10 = ["מלואים", "מה", "מלואים", "מותריהן", "בשריפה", "ואין", "בעלי", "חיים", "מותריהן", "בשריפה"] ∧
     (words.drop 44).take 9 = ["אף", "כל", "מותריהן", "בשריפה", "ואין", "בעלי", "חיים", "מותריהן", "בשריפה"]) ∧
    (exemplar112 paragraph6 7 = extension112 paragraph6 7 ∧ paragraph6.length = 19) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeTransfersInTheOfferingList
