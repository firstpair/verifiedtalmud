import VerifiedTalmud.Catalog
/-! 21b:10. Read only the two recurring predicates and code the prohibited relation as true. The five pairs all appear in the same order. The five contrasts supply ten labels altogether. Each predicate accounts for exactly half of them. -/
namespace Talmud.RavaAlternatesTwoKinshipPredicates
open Catalog

def words : List String := ["ואמר", "רבא", "וכללא", "הוא", "חמותו", "ערוה", "אשת", "חמיו", "מותרת", "בת", "חמותו", "ערוה", "אשת", "בן", "חמותו", "מותרת", "בת", "חמיו", "ערוה", "אשת", "בן", "חמיו", "מותרת", "חורגתו", "ערוה", "אשת", "חורגו", "מותרת", "בת", "חורגתו", "ערוה", "אשת", "בן", "חורגו", "מותרת"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)

def rulings := (words.map letters).filter fun w => w == letters "ערוה" || w == letters "מותרת"
def labels := rulings.map fun w => w == letters "ערוה"

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 2 = ["וכללא", "הוא"] ∧
     (words.drop 4).take 5 = ["חמותו", "ערוה", "אשת", "חמיו", "מותרת"] ∧
     (words.drop 9).take 3 = ["בת", "חמותו", "ערוה"]) ∧
    (labels = (List.replicate 5 [true,false]).flatten) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 23).take 5 = ["חורגתו", "ערוה", "אשת", "חורגו", "מותרת"] ∧
     (words.drop 28).take 7 = ["בת", "חורגתו", "ערוה", "אשת", "בן", "חורגו", "מותרת"]) ∧
    (labels.count true = 5 ∧ labels.count false = 5 ∧ labels.length = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAlternatesTwoKinshipPredicates
