import VerifiedTalmud.Catalog

namespace Talmud.CaptiveLocations
open Catalog
set_option autoImplicit false

def concern (p : Person) (f m t : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((t → f ∨ ¬m))

theorem fixed (f m t : Prop) (x : concern «rav-yehudah-b-yechezkel» f m t) (y : m) (z : t) : f := by
  unfold concern at *
  grind

theorem leftOpen (f m : Prop) : (concern «rav-yehudah-b-yechezkel» f m True ∧ concern «rav-yehudah-b-yechezkel» f m False) ↔ f ∨ ¬m := by
  unfold concern at *
  grind

end Talmud.CaptiveLocations
