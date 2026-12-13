import VerifiedTalmud.Catalog

namespace Talmud.TeacherWages
open Catalog
set_option autoImplicit false

def warning (p : Person) (u f : Prop) := p=«shimon-bar-yochai» ∧ (u → ¬f)

theorem support (u f : Prop) (x : warning «shimon-bar-yochai» u f) (y : f) : ¬u ∧ ¬ warning «shimon-bar-yochai» True f := by
  unfold warning at *
  grind

theorem converse (f : Prop) : (warning «shimon-bar-yochai» True f ∧ warning «shimon-bar-yochai» False f) ↔ ¬f := by
  unfold warning at *
  grind

end Talmud.TeacherWages
