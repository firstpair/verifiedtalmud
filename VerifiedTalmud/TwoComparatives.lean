import VerifiedTalmud.Catalog

namespace Talmud.TwoComparatives
open Catalog

/- SOURCE: Sanhedrin 49a:11–14.
MODELING: For the two verbal comparisons with Joab distinguish applying textual limitations and declining an order. Do not take either contrast to entail the other. -/

def both (p : Person) (restricts : Prop) (declines : Prop) := p=«yoav» ∧ restricts ∧ declines

def one (restricts : Prop) (declines : Prop) := restricts ∨ declines

theorem singleGroundInadequate (restricts : Prop) (declines : Prop) : one restricts declines ∧ ¬both «yoav» restricts declines ↔ ¬(restricts ↔ declines) := by
  unfold both one at *
  grind

theorem testingOneGround (restricts : Prop) (declines : Prop) : ¬(both «yoav» restricts declines ↔ both «yoav» (¬restricts) declines) ↔ declines := by
  unfold both at *
  grind

end Talmud.TwoComparatives
