import VerifiedTalmud.Catalog

namespace Talmud.FoldedCloth
open Catalog
set_option autoImplicit false

def cover (p : Person) (t q a : Prop) := p=«rami-b-yechezkel» ∧ ((q ↔ t) ∧ ¬a)

theorem difference (t q a : Prop) (x : cover «rami-b-yechezkel» t q a) : (¬q ∧ ¬a ↔ ¬t) ∧ ((¬a → q) ↔ t) := by
  unfold cover at *
  grind

theorem change (t q a : Prop) (x : cover «rami-b-yechezkel» t q a) : cover «rami-b-yechezkel» (¬t) (¬q) a ∧ ¬cover «rami-b-yechezkel» (¬t) q a := by
  unfold cover at *
  grind

end Talmud.FoldedCloth
