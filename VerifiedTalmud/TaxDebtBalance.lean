import VerifiedTalmud.Catalog

namespace Talmud.TaxDebtBalance
open Catalog
set_option autoImplicit false

def changeDue (u d r : Nat) := (0<d ∧ d<u ∧ d+r=u)

theorem limits (u d r : Nat) (x : changeDue u d r) : 0<r ∧ r<u := by
  unfold changeDue at *
  grind

theorem inverse (u d r a b : Nat) (x : changeDue u d r) (y : changeDue u a b) : (d<a ↔ b<r) ∧ (d=a ↔ r=b) := by
  unfold changeDue at *
  grind

end Talmud.TaxDebtBalance
