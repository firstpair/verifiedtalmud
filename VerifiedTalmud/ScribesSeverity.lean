import VerifiedTalmud.Catalog

namespace Talmud.ScribesSeverity
open Catalog
set_option autoImplicit false

def severity (p : Person) (s d : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((s → d))

theorem mild (s d : Prop) (x : severity «rabbi-yishmael-b-elisha» s d) (h : ¬d) : ¬s ∧ ¬severity «rabbi-yishmael-b-elisha» True d := by
  unfold severity at *
  grind

theorem strict (d : Prop) : (severity «rabbi-yishmael-b-elisha» True d ∧ severity «rabbi-yishmael-b-elisha» False d) ↔ d := by
  unfold severity at *
  grind

end Talmud.ScribesSeverity
