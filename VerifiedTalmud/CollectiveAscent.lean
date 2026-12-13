import VerifiedTalmud.Catalog

namespace Talmud.CollectiveAscent
open Catalog
set_option autoImplicit false

def covers (p : Person) (m i : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (m ∨ i) ∨ p=«rav-zera» ∧ m

theorem difference (m i : Prop) : covers «rav-yehudah-b-yechezkel» m i ∧ ¬covers «rav-zera» m i ↔ i ∧ ¬m := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rav-zera» := by decide
  unfold covers at *
  grind

theorem agreement (m i : Prop) : (covers «rav-yehudah-b-yechezkel» m i ↔ covers «rav-zera» m i) ↔ (i → m) := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rav-zera» := by decide
  unfold covers at *
  grind

end Talmud.CollectiveAscent
