import VerifiedTalmud.Catalog

namespace Talmud.SepphorisHint
open Catalog
set_option autoImplicit false

def message (p : Person) (d i h : Prop) := p=«bar-kappara» ∧ ((h ↔ d ∨ i))

theorem speaker (d i h : Prop) (x : message «bar-kappara» d i h) (q : ¬d) (r : h) : i ∧ message «bar-kappara» True False h ∧ ¬message «bar-kappara» False False h := by
  unfold message at *
  grind

theorem difference (i h : Prop) : (message «bar-kappara» True i h ∧ message «bar-kappara» False i h) ↔ i ∧ h := by
  unfold message at *
  grind

end Talmud.SepphorisHint
