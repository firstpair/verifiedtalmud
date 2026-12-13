import VerifiedTalmud.Catalog

namespace Talmud.NeedleThread
open Catalog
set_option autoImplicit false

def report (p : Person) (s k f : Prop) := p=«rav» ∧ (s ∧ (k → ¬f))

theorem objection (s k f : Prop) (h : report «rav» s k f) (x : f) : s ∧ ¬k := by
  unfold report at *
  grind

theorem limit (s k : Prop) (h : report «rav» s k False) : report «rav» s (¬k) False ∧ s := by
  unfold report at *
  grind

end Talmud.NeedleThread
