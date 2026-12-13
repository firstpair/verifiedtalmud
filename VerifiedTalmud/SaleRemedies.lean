import VerifiedTalmud.Catalog

namespace Talmud.SaleRemedies
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 4:3:2.
MODELING: Compare net cash returned by Rabbi’s price correction and Johanan’s rescission in a qualifying overcharge. Rescission also returns the item. -/

def rebate (p : Person) (paid : Nat) (value : Nat) (returned : Nat) := p=rabi ∧ value≤paid ∧ returned=paid-value

def refund (p : Person) (paid : Nat) (returned : Nat) := p=«rabbi-yochanan-b-napacha» ∧ returned=paid

theorem cashCoincidence (paid : Nat) (value : Nat) (returned : Nat) : rebate rabi paid value returned ∧ refund «rabbi-yochanan-b-napacha» paid returned ↔ value=0 ∧ returned=paid := by
  unfold rebate refund at *
  grind

theorem survivingPrice (paid : Nat) (value : Nat) (returned : Nat) : rebate rabi paid value returned → paid-returned=value ∧ (returned<paid ↔ value>0) := by
  unfold rebate at *
  grind

end Talmud.SaleRemedies
