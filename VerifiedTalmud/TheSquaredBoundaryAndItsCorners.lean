import VerifiedTalmud.Catalog
/-! 53a:1. Work in one quadrant before measuring the travel limit. Keep the northern extent fixed and move the eastern line outward to the qualifying residence. The two extrema suffice for the bounding rectangle. Its corner is included and moving one unit beyond either coordinate leaves the rectangle. -/
namespace Talmud.TheSquaredBoundaryAndItsCorners
open Catalog

def words : List String := ["וגשרים", "ונפשות", "שיש", "בהן", "בית", "דירה", "מוציאין", "את", "המדה", "כנגדן", "ועושין", "אותה", "כמין", "טבלא", "מרובעת", "כדי", "שיהא", "נשכר", "את", "הזויות:"]

abbrev squared167 (east north x y : Nat) := x ≤ east ∧ y ≤ north

theorem textualCase (e d n x y : Nat) :
    ((words.drop 0).take 10 = ["וגשרים", "ונפשות", "שיש", "בהן", "בית", "דירה", "מוציאין", "את", "המדה", "כנגדן"]) ∧
    ((squared167 (e+d) n x y ∧ ¬ squared167 e n x y) ↔ e < x ∧ x ≤ e+d ∧ y ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold squared167
  omega

theorem consequence (e n : Nat) :
    ((words.drop 10).take 10 = ["ועושין", "אותה", "כמין", "טבלא", "מרובעת", "כדי", "שיהא", "נשכר", "את", "הזויות:"]) ∧
    (squared167 e n e n ∧ ¬ squared167 e n (e+1) n ∧ ¬ squared167 e n e (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold squared167
  omega

end Talmud.TheSquaredBoundaryAndItsCorners
