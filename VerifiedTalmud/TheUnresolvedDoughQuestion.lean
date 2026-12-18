import VerifiedTalmud.Catalog
/-! 38b:10. Read the question with 38b:9 and the aligned expansion. Assume minority restrictions would ordinarily lapse. The observed survival of the boundary rule calls for an explanation. The preceding distinction leaves property intact. Compare the same minority and survival facts under both classifications before the answers beginning at 38b:11. -/
namespace Talmud.TheUnresolvedDoughQuestion
open Catalog

def words : List String := ["וטעמא", "מאי"]

abbrev puzzle2128 (minority restriction survives : Bool) := minority && restriction && survives

theorem textualCase (m s : Bool) :
    ((words.drop 0).take 2 = ["וטעמא", "מאי"]) ∧
    (puzzle2128 m true s = true ↔ m = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (m s : Bool) :
    ((words.drop 0).take 2 = ["וטעמא", "מאי"]) ∧
    (puzzle2128 m true s ≠ puzzle2128 m false s ↔ m = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.TheUnresolvedDoughQuestion
