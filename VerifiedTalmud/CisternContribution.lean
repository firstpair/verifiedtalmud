import VerifiedTalmud.Catalog

namespace Talmud.CisternContribution
open Catalog
set_option autoImplicit false

def assess (p : Person) (s g l : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (¬s ∨ (¬g ∧ ¬l))

theorem scholar (g l : Prop) : assess «rav-yehudah-b-yechezkel» True g l ↔ ¬(g ∨ l) := by
  unfold assess at *
  grind

theorem owner (s : Prop) (x : assess «rav-yehudah-b-yechezkel» s True False) : assess «rav-yehudah-b-yechezkel» s False True ∧ assess «rav-yehudah-b-yechezkel» s False False := by
  unfold assess at *
  grind

end Talmud.CisternContribution
