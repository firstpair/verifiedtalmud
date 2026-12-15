import VerifiedTalmud.Catalog
/-! 100a:10. The first flag marks one who covered his feet (defecated), the second one who passed water; the value 2 stands for immersion, 1 for sanctifying hands and feet, 0 for nothing. Whoever covered his feet requires immersion. The values are as before. Whoever passed water requires sanctification of hands and feet, which is less than immersion. -/
namespace Talmud.CoveringTheFeetOrPassingWater
open Catalog

def words : List String := ["והורידו", "כהן", "גדול", "לבית", "הטבילה", "זה", "הכלל", "היה", "במקדש", "כל", "המסיך", "את", "רגליו", "טעון", "טבילה", "וכל", "המטיל", "מים", "טעון", "קדוש", "ידים", "ורגלים"]

abbrev rite (covered urinated : Bool) : Nat := if covered then 2 else if urinated then 1 else 0

theorem textualCase (u : Bool) :
    ((words.drop 9).take 6 = ["כל", "המסיך", "את", "רגליו", "טעון", "טבילה"]) ∧
    (rite true u = 2) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (c : Bool) :
    ((words.drop 15).take 7 = ["וכל", "המטיל", "מים", "טעון", "קדוש", "ידים", "ורגלים"]) ∧
    (rite false true = 1 ∧ rite false false = 0 ∧ rite c true ≥ 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CoveringTheFeetOrPassingWater
