import VerifiedTalmud.Catalog

namespace Talmud.LeavenDefinitions
open Catalog
set_option autoImplicit false

def benefit (p : Person) (m : Prop) := p=«rabbi-yehudah-b-ilai» ∧ m

theorem separation (m : Prop) : ¬(benefit «rabbi-meir» m ↔ benefit «rabbi-yehudah-b-ilai» m) ↔ m := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold benefit at *
  grind

theorem burning (m : Prop) (h : benefit «rabbi-yehudah-b-ilai» m) : ¬benefit «rabbi-meir» m ∧ ¬benefit «rabbi-yehudah-b-ilai» (¬m) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold benefit at *
  grind

end Talmud.LeavenDefinitions
