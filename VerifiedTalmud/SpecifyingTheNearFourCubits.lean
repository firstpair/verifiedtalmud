import VerifiedTalmud.Catalog
/-! 50b:12. In the case described, take the far edge of the selected four cubits as the measured endpoint. A near location contained within the limit suffices. With the tree straddling the limit, failure to designate the near portion leaves open a choice beyond the limit. -/
namespace Talmud.SpecifyingTheNearFourCubits
open Catalog

def words : List String := ["אי", "סיים", "ד\"א", "מצי", "אזיל", "ואי", "לא", "לא", "מצי", "אזיל"]

abbrev canGo126 (specified : Bool) (furthest : Nat) := specified = true ∧ furthest ≤ 2000

theorem textualCase (d : Nat) :
    ((words.drop 0).take 5 = ["אי", "סיים", "ד\"א", "מצי", "אזיל"]) ∧
    (d + 4 ≤ 2000 → canGo126 true (d+4)) := by
  refine ⟨by decide, ?_⟩
  simp [canGo126]

theorem consequence (d : Nat) :
    ((words.drop 5).take 5 = ["ואי", "לא", "לא", "מצי", "אזיל"]) ∧
    (¬ canGo126 false d ∧ ¬ canGo126 true (2001+d)) := by
  refine ⟨by decide, ?_⟩
  simp [canGo126]; omega

end Talmud.SpecifyingTheNearFourCubits
