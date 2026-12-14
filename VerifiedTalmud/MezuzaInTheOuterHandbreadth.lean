import VerifiedTalmud.Catalog
/-! 33a:1. The number counts handbreadths from the outer edge of the doorway, the flag marks a placement deeper toward the house; the mezuza goes in the handbreadth next to the public domain. One might have thought the farther inside the better; it teaches the outer handbreadth. -/
namespace Talmud.MezuzaInTheOuterHandbreadth
open Catalog

def words : List String := ["בטפח", "הסמוך", "לרשות", "הרבים", "כמה", "דמרחק", "מעלי", "קמ\"ל"]

abbrev mezuzaPlaced (handbreadthsFromOpening : Nat) (insideHouse : Bool) : Bool := decide (handbreadthsFromOpening ≤ 1) && !insideHouse

theorem textualCase  :
    ((words.drop 0).take 4 = ["בטפח", "הסמוך", "לרשות", "הרבים"]) ∧
    (mezuzaPlaced 1 false = true ∧ mezuzaPlaced 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["כמה", "דמרחק", "מעלי"]) ∧
    (mezuzaPlaced 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MezuzaInTheOuterHandbreadth
