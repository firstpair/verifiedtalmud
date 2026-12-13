import VerifiedTalmud.Catalog

namespace Talmud.HeardForgot
open Catalog
set_option autoImplicit false

def report (p : Person) (h k : Prop) := p=«moses» ∧ (h ∧ ¬k)

theorem distinguish (h k : Prop) (x : report «moses» h k) : ¬(¬k → ¬h) ∧ ¬(h → k) := by
  unfold report at *
  grind

theorem disjunction (h k : Prop) : (¬k ↔ (report «moses» h k ∨ (¬h ∧ ¬k))) := by
  unfold report at *
  grind

end Talmud.HeardForgot
