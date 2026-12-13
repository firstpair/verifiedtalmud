import VerifiedTalmud.Catalog

namespace Talmud.FootPartition
open Catalog
set_option autoImplicit false

def outer (p : Person) (e d : Prop) := p=«rabbi-akiva» ∧ (e ∧ d)

theorem repair (e d : Prop) : (e ∧ ¬outer «rabbi-akiva» e d) ↔ e ∧ ¬d := by
  unfold outer at *
  grind

theorem entry (e d : Prop) (x : outer «rabbi-akiva» e d) : ¬outer «rabbi-akiva» e (¬d) ∧ ¬outer «rabbi-akiva» (¬e) d := by
  unfold outer at *
  grind

end Talmud.FootPartition
