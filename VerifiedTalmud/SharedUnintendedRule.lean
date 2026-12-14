import VerifiedTalmud.Catalog

namespace Talmud.SharedUnintendedRule
open Catalog
set_option autoImplicit false

def report (p : Person) (s b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((b ↔ s))

theorem explain (s b t d : Prop) (x : report «rabbi-yehudah-b-ilai» s b) (y : report «rabbi-yehudah-b-ilai» t d) : ¬(b ↔ d) ↔ ¬(s ↔ t) := by
  unfold report at *
  grind

theorem impossible (s b : Prop) (x : report «rabbi-yehudah-b-ilai» s b) : ¬report «rabbi-yehudah-b-ilai» s (¬b) ∧ report «rabbi-yehudah-b-ilai» (¬s) (¬b) := by
  unfold report at *
  grind

end Talmud.SharedUnintendedRule
