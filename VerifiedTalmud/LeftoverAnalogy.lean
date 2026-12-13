import VerifiedTalmud.Catalog

namespace Talmud.LeftoverAnalogy
open Catalog
set_option autoImplicit false

def time (p : Person) (l d : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (l ∨ d)

theorem night (l : Prop) : (time «rabbi-yishmael-b-elisha» l False ∧ time «rabbi-yishmael-b-elisha» l True) ↔ l := by
  unfold time at *
  grind

theorem contrast (l d : Prop) (x : time «rabbi-yishmael-b-elisha» l d) (y : ¬ time «rabbi-yishmael-b-elisha» False d) : l ∧ ¬d ∧ ¬ time «rabbi-yishmael-b-elisha» (¬l) d := by
  unfold time at *
  grind

end Talmud.LeftoverAnalogy
