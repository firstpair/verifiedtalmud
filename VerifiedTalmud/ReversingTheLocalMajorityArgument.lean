import VerifiedTalmud.Catalog
/-! 27a:17. The preceding argument compares two grains of earth to one of corpse dust. The clause completed on 27b reverses their roles. These can occur in different local samples. Combine a sample favoring dust by one grain with a sample favoring earth by one. Both local inequalities hold even when the combined totals are equal. This illustrates the objection without assuming that either sample must occur. -/
namespace Talmud.ReversingTheLocalMajorityArgument
open Catalog

def words : List String := ["ואמינא", "להו", "אדרבה", "א\"א", "שלא", "ירבו", "שתי", "פרידות", "רקב", "על"]

abbrev dominates181 (a b : Nat) := b < a

theorem textualCase  :
    ((words.drop 0).take 10 = ["ואמינא", "להו", "אדרבה", "א\"א", "שלא", "ירבו", "שתי", "פרידות", "רקב", "על"]) ∧
    (dominates181 2 1 ∧ ¬ dominates181 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    ((words.drop 2).take 8 = ["אדרבה", "א\"א", "שלא", "ירבו", "שתי", "פרידות", "רקב", "על"]) ∧
    (dominates181 (a+1) a ∧ dominates181 (b+1) b ∧ (a+1)+b = a+(b+1)) := by
  refine ⟨by decide, ?_⟩
  unfold dominates181
  omega

end Talmud.ReversingTheLocalMajorityArgument
