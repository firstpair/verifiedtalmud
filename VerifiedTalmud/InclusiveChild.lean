import VerifiedTalmud.Catalog

namespace Talmud.InclusiveChild
open Catalog
set_option autoImplicit false

def exempt (p : Person) (o m : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (o ∨ m)

theorem addition (o m : Prop) : exempt «rav-yehudah-b-yechezkel» o m ∧ ¬o ↔ m ∧ ¬o := by
  unfold exempt at *
  grind

theorem substitution (o m : Prop) : exempt «rav-yehudah-b-yechezkel» o m ↔ exempt «rav-yehudah-b-yechezkel» m o := by
  unfold exempt at *
  grind

end Talmud.InclusiveChild
