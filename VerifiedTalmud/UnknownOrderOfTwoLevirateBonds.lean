import VerifiedTalmud.Catalog
/-! 28a:4–6. Model the rejected simultaneity suggestion by equality of times. Under either strict order one bond arose earlier. Exhibit the second actor’s proposed chronology. His own wife’s bond arose first even though his marriage occurred second. -/
namespace Talmud.UnknownOrderOfTwoLevirateBonds
open Catalog

def paragraph4 : List String := ["ונימא", "להו", "דנפול", "בבת", "אחת", "ורבי", "יוסי", "הגלילי", "היא", "דאמר", "אפשר", "לצמצם", "לא", "סתם", "לן", "תנא", "כר'", "יוסי", "הגלילי"]
def paragraph5 : List String := ["ולימא", "ליה", "דלא", "ידעינן", "הי", "נפול", "ברישא"]
def paragraph6 : List String := ["אי", "הכי", "היינו", "דקתני", "קדמו", "וכנסו", "יוציאו", "בשלמא", "ראשונה", "אמרינן", "ליה", "מאן", "שריא", "לך", "אלא", "שניה", "אמר", "חבראי", "שניה", "ייבם", "אנא", "ראשונה", "מייבם"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev simultaneous (a b : Nat) := a = b
abbrev possibleEarlier (t u : Nat) := t < u

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 5).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 12 = ["ונימא", "להו", "דנפול", "בבת", "אחת", "ורבי", "יוסי", "הגלילי", "היא", "דאמר", "אפשר", "לצמצם"] ∧
     (words.drop 19).take 7 = ["ולימא", "ליה", "דלא", "ידעינן", "הי", "נפול", "ברישא"]) ∧
    (¬ simultaneous a b ↔ possibleEarlier a b ∨ possibleEarlier b a) := by
  refine ⟨by decide, ?_⟩
  unfold simultaneous possibleEarlier; omega

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 40).take 9 = ["אלא", "שניה", "אמר", "חבראי", "שניה", "ייבם", "אנא", "ראשונה", "מייבם"]) ∧
    (possibleEarlier 1 2 ∧ ¬ possibleEarlier 2 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnknownOrderOfTwoLevirateBonds
