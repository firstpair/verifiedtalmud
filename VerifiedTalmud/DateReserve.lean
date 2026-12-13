import VerifiedTalmud.Catalog

namespace Talmud.DateReserve
open Catalog

/- SOURCE: Pesachim 113a:8.
MODELING: Use the English reading of Rava's three-seah limit as a household reserve. Assume stock is split between retention and sale. No claim is made that the entire allowance must be used. -/

def split (p : Person) (stock : Nat) (retained : Nat) (sold : Nat) := p=rava ∧ stock=retained+sold ∧ retained≤3

theorem minimumSale (stock : Nat) (retained : Nat) (sold : Nat) : split rava stock retained sold → stock-3≤sold := by
  unfold split at *
  grind

theorem exactReserve (stock : Nat) (retained : Nat) (sold : Nat) : split rava stock retained sold → 3≤stock → (sold=stock-3 ↔ retained=3) := by
  unfold split at *
  grind

end Talmud.DateReserve
