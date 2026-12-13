import VerifiedTalmud.Catalog

namespace Talmud.HearthFit
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 6:4:4.
MODELING: Take Joshua ben Levi’s length discussion with the explanation limiting the hearth to one cubit. Test the equal-margin reading of the scales simile conditionally, without settling the cubit variant. -/

def centered (p : Person) (cubit : Nat) (log : Nat) (leftGap : Nat) (rightGap : Nat) := p=«rebbi-onias» ∧ leftGap=rightGap ∧ leftGap+log+rightGap=cubit

theorem noOverhang (cubit : Nat) (log : Nat) (leftGap : Nat) (rightGap : Nat) : centered «rebbi-onias» cubit log leftGap rightGap → (log=cubit ↔ leftGap=0 ∧ rightGap=0) := by
  unfold centered at *
  grind

theorem twoMargins (cubit : Nat) (log : Nat) (leftGap : Nat) (rightGap : Nat) : centered «rebbi-onias» cubit log leftGap rightGap → log<cubit → log+2≤cubit := by
  unfold centered at *
  grind

end Talmud.HearthFit
