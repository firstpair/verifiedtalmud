import VerifiedTalmud.Catalog

namespace Talmud.SanctifyingDay
open Catalog

/- SOURCE: Sanhedrin 10b:3.
MODELING: Rava distinguishes active sanctification on day thirty from no active rite on the following day. Count judges required for the rite only. -/

def rule (p : Person) (day : Nat) (judges : Nat) := p=rava ∧ ((day=30 ∧ judges=3) ∨ (day=31 ∧ judges=0))

theorem inverseCount (day : Nat) (judges : Nat) : rule rava day judges → (0<judges ↔ day=30) := by
  unfold rule at *
  grind

theorem dateShift (day : Nat) (judges : Nat) (later : Nat) : rule rava day judges → rule rava (day+1) later → judges=later+3 := by
  unfold rule at *
  grind

end Talmud.SanctifyingDay
