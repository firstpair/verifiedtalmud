import VerifiedTalmud.Catalog

namespace Talmud.GenerationalLimit
open Catalog

/- SOURCE: Ketubot 77b:11–12.
MODELING: Treat the pillar tradition as an upper bound of two per generation. Count the observed case separately from others, without deciding the identity of anyone else. -/

def rare (others : Nat) (total : Nat) := total=others+1 ∧ (total=1 ∨ total=2)

theorem remainingCapacity (others : Nat) (total : Nat) : rare others total → others≤1 := by
  unfold rare at *
  grind

theorem saturation (others : Nat) (total : Nat) : rare others total → 0<others → total=2 ∧ others=1 := by
  unfold rare at *
  grind

end Talmud.GenerationalLimit
