import VerifiedTalmud.Catalog
/-! 6b:3. Pit. Cycle. -/
namespace Talmud.PitProvesAgain
open Catalog

def words : List String := ["בור", "תוכיח", "וחזר", "הדין"]

abbrev proves5065 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["בור", "תוכיח"]) ∧
    (proves5065 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["וחזר", "הדין"]) ∧
    (proves5065 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PitProvesAgain
