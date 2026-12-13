import VerifiedTalmud.Catalog

namespace Talmud.FifthHourFeed
open Catalog
set_option autoImplicit false

def clocks (p : Person) (e f : Prop) := p=«rabbi-meir» ∧ (e ↔ f) ∨ p=«rabbi-yehudah-b-ilai» ∧ ¬e ∧ f

theorem fifth (e f : Prop) (h : clocks «rabbi-yehudah-b-ilai» e f) : ¬clocks «rabbi-meir» e f ∧ ¬(f → e) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold clocks at *
  grind

theorem direction (e f : Prop) (h : clocks «rabbi-yehudah-b-ilai» e f ∨ clocks «rabbi-meir» e f) : (e → f) ∧ (¬(f → e) ↔ clocks «rabbi-yehudah-b-ilai» e f) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold clocks at *
  grind

end Talmud.FifthHourFeed
