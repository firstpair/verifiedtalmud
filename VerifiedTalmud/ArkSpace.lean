import VerifiedTalmud.Catalog

namespace Talmud.ArkSpace
open Catalog

/- SOURCE: Megillah 10b:16–17.
MODELING: Test Levi’s tradition against additive placement on one axis. Scale each cubit by an arbitrary positive number of ticks. -/

def data (p : Person) (unit : Nat) (leftGap : Nat) (rightGap : Nat) (span : Nat) := p=«rabbi-levi» ∧ 0<unit ∧ leftGap=10*unit ∧ rightGap=10*unit ∧ span=20*unit

theorem noRoom (unit : Nat) (leftGap : Nat) (rightGap : Nat) (span : Nat) (width : Nat) : data «rabbi-levi» unit leftGap rightGap span → (leftGap+width+rightGap≤span ↔ width=0) := by
  unfold data at *
  grind

theorem requiredEnlargement (unit : Nat) (leftGap : Nat) (rightGap : Nat) (span : Nat) (width : Nat) : data «rabbi-levi» unit leftGap rightGap span → ∀ n : Nat, leftGap+width+rightGap≤span+n ↔ width≤n := by
  unfold data at *
  grind

end Talmud.ArkSpace
