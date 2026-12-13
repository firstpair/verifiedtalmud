import VerifiedTalmud.Catalog

namespace Talmud.FlourRemainders
open Catalog
set_option autoImplicit false

def position (p : Person) (t f : Prop) := p=«rabbi-meir» ∧ ¬t ∧ ¬f ∨ p=«rabbi-yehudah-b-ilai» ∧ t ∧ f

theorem uniform (t f : Prop) (h : position «rabbi-meir» t f ∨ position «rabbi-yehudah-b-ilai» t f) : (t ↔ f) ∧ (t ↔ position «rabbi-yehudah-b-ilai» t f) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold position at *
  grind

theorem exception (t f : Prop) (h : t) (k : ¬f) : ¬position «rabbi-meir» t f ∧ ¬position «rabbi-yehudah-b-ilai» t f := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold position at *
  grind

end Talmud.FlourRemainders
