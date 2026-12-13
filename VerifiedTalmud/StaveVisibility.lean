import VerifiedTalmud.Catalog

namespace Talmud.StaveVisibility
open Catalog
set_option autoImplicit false

def curtain (p : Person) (o b v : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((v ↔ o ∨ b) ∧ ¬b)

theorem infer (o b v : Prop) (h : curtain «rav-yehudah-b-yechezkel» o b v) (x : v) : o ∧ ¬b := by
  unfold curtain at *
  grind

theorem compatibility (o : Prop) : curtain «rav-yehudah-b-yechezkel» o False True ↔ o := by
  unfold curtain at *
  grind

end Talmud.StaveVisibility
