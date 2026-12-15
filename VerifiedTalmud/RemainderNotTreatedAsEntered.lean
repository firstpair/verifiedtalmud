import VerifiedTalmud.Catalog
/-! 82a:14. Strength 2 stands for the outside, where improper intent disqualifies; 1 for the inside, where it does not. Even outside, the remainder of the blood is not treated as having gone out. Where intent has less force, the remainder is all the more not treated as having entered. -/
namespace Talmud.RemainderNotTreatedAsEntered
open Catalog

def words : List String := ["א\"ר", "יוסי", "הגלילי", "מה", "אם", "במקום", "שהמחשבה", "פוסלת", "בחוץ", "לא", "עשה", "את", "המשויר", "כיוצא", "מקום", "שאין", "המחשבה", "פוסלת", "בפנים", "אינו", "דין", "שלא", "נעשה", "את", "המשויר", "כנכנס"]

abbrev strength (outside : Bool) : Nat := if outside then 2 else 1
abbrev remnantCounts (s : Nat) : Bool := decide (s > 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 1 = ["הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 5).take 9 = ["במקום", "שהמחשבה", "פוסלת", "בחוץ", "לא", "עשה", "את", "המשויר", "כיוצא"]) ∧
    (strength false < strength true ∧ remnantCounts (strength true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 19).take 7 = ["אינו", "דין", "שלא", "נעשה", "את", "המשויר", "כנכנס"]) ∧
    (remnantCounts (strength false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemainderNotTreatedAsEntered
