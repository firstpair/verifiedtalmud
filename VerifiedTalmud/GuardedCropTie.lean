import VerifiedTalmud.Catalog

namespace Talmud.GuardedCropTie
open Catalog

/- SOURCE: Jerusalem Talmud Demai 1:1:5.
MODELING: Test the majority reading offered for Resh Lakish against the separately mentioned equal case. Classify ties as demai without deriving a ruling on certainty from the majority rules. -/

def majority (p : Person) (guarded : Nat) (free : Nat) := p=«rabbi-shimon-b-lakish» ∧ free<guarded

theorem switchToMajority (guarded : Nat) (free : Nat) (added : Nat) : guarded≤free → (majority «rabbi-shimon-b-lakish» (guarded+added) free ↔ free-guarded<added) := by
  unfold majority at *
  grind

theorem fragileMajority (guarded : Nat) (free : Nat) : majority «rabbi-shimon-b-lakish» guarded free → ¬majority «rabbi-shimon-b-lakish» guarded (free+1) → guarded=free+1 ∧ ¬guarded<free+1 := by
  unfold majority at *
  grind

end Talmud.GuardedCropTie
