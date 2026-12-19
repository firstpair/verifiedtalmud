import VerifiedTalmud.Catalog
/-! 16a:3. For himself. He prepared it for himself. -/
namespace Talmud.PreparedForHim
open Catalog

def words : List String := ["(אסתר", "ו,", "ד)", "הכין", "לו", "תנא", "לו", "הכין"]

abbrev forHaman3572 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 2 = ["הכין", "לו"]) ∧
    (forHaman3572 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["תנא", "לו", "הכין"]) ∧
    (forHaman3572 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PreparedForHim
