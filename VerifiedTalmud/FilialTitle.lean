import VerifiedTalmud.Catalog

namespace Talmud.FilialTitle
open Catalog
set_option autoImplicit false

def called (p : Person) (b : Prop) := p=«rabbi-meir» ∨ p=«rabbi-yehudah-b-ilai» ∧ b

theorem diagnostic (b : Prop) : called «rabbi-meir» b ∧ ¬called «rabbi-yehudah-b-ilai» b ↔ ¬b := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold called at *
  grind

theorem variation (b c : Prop) (h : called «rabbi-yehudah-b-ilai» b) (j : ¬called «rabbi-yehudah-b-ilai» c) : ¬(b ↔ c) ∧ called «rabbi-meir» b ∧ called «rabbi-meir» c := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold called at *
  grind

end Talmud.FilialTitle
