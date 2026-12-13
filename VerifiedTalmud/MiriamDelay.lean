import VerifiedTalmud.Catalog

namespace Talmud.MiriamDelay
open Catalog

/- SOURCE: Sotah 9b:8.
MODELING: Compare the stated hour for Moses with seven days for Miriam using a conventional 24 equal hours per day. Do not extrapolate a universal reward ratio. -/

def delay (p : Person) (hour : Nat) (day : Nat) (waited : Nat) := p=«miriam» ∧ day=24*hour ∧ waited=7*day

theorem ratio (hour : Nat) (day : Nat) (waited : Nat) : delay «miriam» hour day waited → waited=168*hour := by
  unfold delay at *
  grind

theorem excessTime (hour : Nat) (day : Nat) (waited : Nat) : delay «miriam» hour day waited → waited-hour=167*hour := by
  unfold delay at *
  grind

end Talmud.MiriamDelay
