import VerifiedTalmud.Catalog

namespace Talmud.RavaCounterintuitiveVerdict
open Catalog

/- SOURCE: Sanhedrin 100a:2.
MODELING: Rava's contrasting expressions mark opposite unexpected rulings. For a single decision assume exactly one ground and no other use of either expression. -/

def record (p : Person) (permits : Prop) (forbids : Prop) (crow : Prop) (dove : Prop) := p=rava ∧ (permits ∨ forbids) ∧ ¬(permits ∧ forbids) ∧ (crow ↔ permits) ∧ (dove ↔ forbids)

theorem exclusiveImagery (permits : Prop) (forbids : Prop) (crow : Prop) (dove : Prop) : record rava permits forbids crow dove → (crow ∨ dove) ∧ ¬(crow ∧ dove) := by
  unfold record at *
  grind

theorem inferringTheOtherGround (permits : Prop) (forbids : Prop) (crow : Prop) (dove : Prop) : record rava permits forbids crow dove → ¬crow → forbids ∧ dove ∧ ¬permits := by
  unfold record at *
  grind

end Talmud.RavaCounterintuitiveVerdict
