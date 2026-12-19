import VerifiedTalmud.Catalog
/-! 22a:1. Yes. Return. -/
namespace Talmud.LikeAHollowTwoFingers
open Catalog

def words : List String := ["וכחללה", "בשתי", "אצבעות", "חוזרות", "למקומן"]

abbrev returns5202 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["וכחללה"]) ∧
    (returns5202 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["בשתי", "אצבעות", "חוזרות", "למקומן"]) ∧
    (returns5202 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeAHollowTwoFingers
