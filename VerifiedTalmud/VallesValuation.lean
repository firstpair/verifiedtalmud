import VerifiedTalmud.Catalog

namespace Talmud.VallesValuation
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:1:7.
MODELING: Hillel son of Valles and Mana have equally valued garments in the account. Use the Hebrew thirty myriads, not thirty thousand as in English. Focus on valuation rather than conflicting disposition variants. -/

def valuation (p : Person) (unit : Nat) (value : Nat) (other : Nat) := p=«rabbi-hillel-b-rabbi-valles» ∧ value=30*unit ∧ value=other

theorem combinedValuation (value : Nat) (other : Nat) : valuation «rabbi-hillel-b-rabbi-valles» 10000 value other → value+other=600000 := by
  unfold valuation at *
  grind

theorem scaleDiscrepancy (unit : Nat) (value : Nat) (other : Nat) : valuation «rabbi-hillel-b-rabbi-valles» unit value other → (other=30000 ↔ unit=1000) := by
  unfold valuation at *
  grind

end Talmud.VallesValuation
