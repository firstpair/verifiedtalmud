import VerifiedTalmud.Catalog

namespace Talmud.OverloadRelief
open Catalog

/- SOURCE: Bava Metzia 32b:4–5.
MODELING: Yose the Galilean restricts the duty to loads within capacity. Compare the textual reading only, without settling the source of the welfare duty. -/

def overloadRelief (p : Person) (load : Nat) (capacity : Nat) (reduction : Nat) := p=«rabbi-yose-hagelili» ∧ (capacity<load ∧ load-reduction≤capacity)

theorem criterion (load : Nat) (capacity : Nat) (reduction : Nat) : overloadRelief «rabbi-yose-hagelili» load capacity reduction ↔ 0<load-capacity ∧ load-capacity≤reduction := by
  unfold overloadRelief at *
  grind

theorem consequence (load : Nat) (capacity : Nat) : overloadRelief «rabbi-yose-hagelili» load capacity 1 ↔ load=capacity+1 := by
  unfold overloadRelief at *
  grind

end Talmud.OverloadRelief
