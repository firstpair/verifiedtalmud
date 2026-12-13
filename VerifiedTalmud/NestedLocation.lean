import VerifiedTalmud.Catalog

namespace Talmud.NestedLocation
open Catalog

/- SOURCE: Sotah 13b:26.
MODELING: Rabbi Berekhya notes nested signs without identification. Test a finite search model in which each clue narrows candidates and at least two remain. This is one possible explanation of nonidentification. -/

def clues (p : Person) (outer : Nat) (inner : Nat) (possible : Nat) := p=«rabbi-berekhyah» ∧ possible<inner ∧ inner<outer ∧ 2≤possible

theorem residualAmbiguity (outer : Nat) (inner : Nat) (possible : Nat) : clues «rabbi-berekhyah» outer inner possible → 4≤outer := by
  unfold clues at *
  grind

theorem minimalConfiguration (outer : Nat) (inner : Nat) (possible : Nat) : clues «rabbi-berekhyah» outer inner possible → outer=4 → inner=3 ∧ possible=2 := by
  unfold clues at *
  grind

end Talmud.NestedLocation
