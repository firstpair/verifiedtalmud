import VerifiedTalmud.Catalog
/-! 26b:7–8. Distance is in cubits. Within sixteen cubits of the tree the roots follow the tree; beyond that they follow the land. Distance is in cubits from the boundary. A tree within sixteen cubits draws from the neighbour’s land, so it is a robber and first fruits are not brought from it. -/
namespace Talmud.WithinSixteenCubitsOfTheBoundary
open Catalog

def paragraph7 : List String := ["רבינא", "אמר", "לא", "קשיא", "כאן", "בתוך", "שש", "עשרה", "אמה", "כאן", "חוץ", "לשש", "עשרה", "אמה:"]
def paragraph8 : List String := ["אמר", "עולא", "אילן", "הסמוך", "למצר", "בתוך", "שש", "עשרה", "אמה", "גזלן", "הוא", "ואין", "מביאין", "ממנו", "בכורים"]

def words : List String := paragraph7 ++ paragraph8
abbrev followsTree (distance : Nat) : Bool := decide (distance < 16)
abbrev firstFruitsAllowed (distance : Nat) (nearBorder : Bool) : Bool := !(nearBorder && decide (distance < 16))

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «ulla» then decide ((words.drop 14).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 4).take 5 = ["כאן", "בתוך", "שש", "עשרה", "אמה"]) ∧
    (followsTree 10 = true ∧ followsTree 20 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 23).take 6 = ["גזלן", "הוא", "ואין", "מביאין", "ממנו", "בכורים"]) ∧
    (firstFruitsAllowed 10 true = false ∧ firstFruitsAllowed 20 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithinSixteenCubitsOfTheBoundary
