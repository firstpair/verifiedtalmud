import VerifiedTalmud.Catalog
/-! 34a:4. The flag says whether the verse says “every”. Two lessons. -/
namespace Talmud.EveryConsecratedItem
open Catalog

def words : List String := ["אם", "כן", "לימא", "קרא", "בקודש", "מאי", "בכל", "קודש", "ש\"מ", "תרתי"]

abbrev lessons2648 (every : Bool) : Nat := if every then 2 else 1

theorem textualCase  :
    ((words.drop 0).take 5 = ["אם", "כן", "לימא", "קרא", "בקודש"]) ∧
    (lessons2648 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["מאי", "בכל", "קודש", "ש\"מ", "תרתי"]) ∧
    (lessons2648 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EveryConsecratedItem
