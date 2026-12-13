import VerifiedTalmud.Catalog
/-! 47b:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.UnusualHandful
open Catalog

def words : List String := ["אמר", "רב", "פפא", "פשיטא", "לי", "מלא", "קומצו", "כדקמצי", "אינשי", "בעי", "רב", "פפא", "קמץ", "בראשי", "אצבעותיו", "מהו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem usual :
    witness «rav-pappa» = [1, 10] ∧
    atWords ["פשיטא", "לי"] = [3] ∧
    atWords ["מלא", "קומצו", "כדקמצי", "אינשי"] = [5] := by decide

theorem openQuestion :
    witness «rav-pappa» = [1, 10] ∧
    atWords ["רב", "פפא"] = [1, 10] ∧
    atWords ["בעי", "רב", "פפא"] = [9] ∧
    atWords ["קמץ", "בראשי", "אצבעותיו", "מהו"] = [12] := by decide

end Talmud.UnusualHandful
