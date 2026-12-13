import VerifiedTalmud.Catalog

namespace Talmud.AlleyPartition
open Catalog
set_option autoImplicit false

def passage (p : Person) (r w a : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((a ↔ ¬r ∨ w))

theorem effect (r w : Prop) : (passage «rav-yehudah-b-yechezkel» r w True ∧ passage «rav-yehudah-b-yechezkel» r False False) ↔ r ∧ w := by
  unfold passage at *
  grind

theorem test (r a : Prop) : (passage «rav-yehudah-b-yechezkel» r True a ∧ passage «rav-yehudah-b-yechezkel» r False a) ↔ ¬r ∧ a := by
  unfold passage at *
  grind

end Talmud.AlleyPartition
