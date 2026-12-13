import VerifiedTalmud.Catalog

namespace Talmud.LeavenMixtures
open Catalog
set_option autoImplicit false

def grounds (p : Person) (m c k : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (c ∧ (k ↔ ¬m))

theorem mixture (m c k : Prop) (h : grounds «rav-yehudah-b-yechezkel» m c k) : (c ∧ ¬k) ↔ m := by
  unfold grounds at *
  grind

theorem swap (m c k i j : Prop) (h : grounds «rav-yehudah-b-yechezkel» m c k) (a : grounds «rav-yehudah-b-yechezkel» (¬m) i j) : (c ↔ i) ∧ (k ↔ ¬j) := by
  unfold grounds at *
  grind

end Talmud.LeavenMixtures
