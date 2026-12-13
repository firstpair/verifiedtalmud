import VerifiedTalmud.Catalog

namespace Talmud.PartialReceipt
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 7:7:3.
MODELING: Model an admitted part payment against the face of the contract. An oath is necessary for recovery of the disputed balance. Use one hundred zuz per maneh. -/

def claim (face : Nat) (reported : Nat) (remaining : Nat) := 0<reported ∧ reported<face ∧ reported+remaining=face

def collect (remaining : Nat) (oath : Prop) := (0<remaining → oath)

theorem disputedAmount (remaining : Nat) (oath : Prop) : claim 1000 100 remaining → collect remaining oath → remaining=900 ∧ oath := by
  unfold claim collect at *
  grind

theorem noCompleteDischarge (face : Nat) (reported : Nat) (remaining : Nat) : claim face reported remaining → 0<remaining ∧ remaining<face := by
  unfold claim at *
  grind

end Talmud.PartialReceipt
