import VerifiedTalmud.Catalog

namespace Talmud.RemovalQuantity
open Catalog

/- SOURCE: Beitzah 7b:12–13.
MODELING: Yose bar Hanina confines disagreement to removal. For consumption use one olive unit as threshold on either substance considered separately. -/

def both (p : Person) (starter : Nat) (bread : Nat) (unitSize : Nat) := p=«rabbi-yose-b-chanina» ∧ (unitSize≤starter ∧ unitSize≤bread)

theorem criterion (starter : Nat) (bread : Nat) (unitSize : Nat) : both «rabbi-yose-b-chanina» starter bread unitSize ↔ unitSize≤min starter bread := by
  simp [both]; omega

theorem consequence (starter : Nat) (bread : Nat) (unitSize : Nat) (h : starter+bread=2*unitSize) : both «rabbi-yose-b-chanina» starter bread unitSize ↔ starter=bread := by
  unfold both at *
  grind

end Talmud.RemovalQuantity
