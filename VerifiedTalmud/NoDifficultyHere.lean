import VerifiedTalmud.Catalog
/-! 35a:15. None. Not difficult. -/
namespace Talmud.NoDifficultyHere
open Catalog

def words : List String := ["ל\"ק"]

abbrev difficulty4490 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["ל\"ק"]) ∧
    (difficulty4490 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["ל\"ק"]) ∧
    (difficulty4490 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDifficultyHere
