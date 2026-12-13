import VerifiedTalmud.Catalog

namespace Talmud.HouseholdCount
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:2:6.
MODELING: Apply the household count explained for Meir’s uncertain case. Number days from one and leave pure food outside the model. -/

def clean (p : Person) (day : Nat) := p=«rabbi-meir» ∧ 14<day ∧ day≤14+26

theorem remainder (day : Nat) (advance : Nat) : clean «rabbi-meir» day → (clean «rabbi-meir» (day+advance) ↔ advance≤40-day) := by
  unfold clean at *
  grind

theorem entryPoint (day : Nat) : ¬clean «rabbi-meir» day ∧ clean «rabbi-meir» (day+1) ↔ day=14 := by
  unfold clean at *
  grind

end Talmud.HouseholdCount
