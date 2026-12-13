import VerifiedTalmud.Catalog

namespace Talmud.AbsalomIntervals
open Catalog

/- SOURCE: Sanhedrin 69b:7–8.
MODELING: Jedidiah refers to Solomon in the supplied context. Use only the two-year lower bound until Absalom’s shearing and order of flight. No duration is supplied for the exile in this segment. -/

def birthBound (p : Person) (birth : Nat) (shearing : Nat) := p=«king-solomon» ∧ birth+2≤shearing

def flight (p : Person) (birth : Nat) (shearing : Nat) (exile : Nat) (elapsed : Nat) := p=«absalom» ∧ shearing≤exile ∧ elapsed=exile-birth

theorem minimumDelay (birth : Nat) (shearing : Nat) (exile : Nat) (elapsed : Nat) : birthBound «king-solomon» birth shearing → flight «absalom» birth shearing exile elapsed → elapsed≥2 := by
  unfold birthBound flight at *
  grind

theorem equalityCondition (birth : Nat) (shearing : Nat) (exile : Nat) (elapsed : Nat) : birthBound «king-solomon» birth shearing → flight «absalom» birth shearing exile elapsed → (elapsed=2 ↔ shearing=birth+2 ∧ exile=shearing) := by
  unfold birthBound flight at *
  grind

end Talmud.AbsalomIntervals
