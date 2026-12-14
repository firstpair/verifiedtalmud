import VerifiedTalmud.Catalog

namespace Talmud.FallenWallRange
open Catalog

/- SOURCE: Eruvin 93b:13.
MODELING: Test Rav's four-cubit limit in a joint courtyard. Distances are collinear in cubits, both legs in the same direction within a single carrying act. -/

def limitRule (p : Person) (first : Nat) := p=rav ∧ first≤4

theorem combination (first : Nat) (second : Nat) : limitRule rav first → (limitRule rav (first+second) ↔ second≤4-first) := by
  unfold limitRule at *
  grind

theorem noDecompositionDefense (first : Nat) (second : Nat) : limitRule rav first → limitRule rav second → first+second≤8 ∧ (limitRule rav 3 ∧ ¬limitRule rav (3+3)) := by
  unfold limitRule at *
  grind

end Talmud.FallenWallRange
