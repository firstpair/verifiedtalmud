import VerifiedTalmud.Catalog
/-! 26b:1. A boundary strip over which the public has acquired a right may not be destroyed. The flag marks a public right; the number is the distance of the roots from the tree, here within sixteen cubits. Rav Huna son of Rav Yehoshua would have answered that the right holds within sixteen cubits, where the roots belong to the tree, and not beyond sixteen cubits. -/
namespace Talmud.SixteenCubitsOfRoots
open Catalog

def words : List String := ["עד", "דאמרי", "ליה", "הא", "דאמר", "רב", "יהודה", "מצר", "שהחזיקו", "בו", "רבים", "אסור", "לקלקלו", "לבתר", "דנפק", "אמר", "אמאי", "לא", "אמרי", "ליה", "כאן", "בתוך", "שש", "עשרה", "אמה", "כאן", "חוץ", "לשש", "עשרה", "אמה:"]

abbrev mayDestroy (publicRight : Bool) (distance : Nat) : Bool := !publicRight || !decide (distance < 16)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 6 = ["מצר", "שהחזיקו", "בו", "רבים", "אסור", "לקלקלו"]) ∧
    (mayDestroy p 10 = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 9 = ["כאן", "בתוך", "שש", "עשרה", "אמה", "כאן", "חוץ", "לשש", "עשרה"]) ∧
    (mayDestroy true d = true ↔ 16 ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [mayDestroy] <;> omega

end Talmud.SixteenCubitsOfRoots
