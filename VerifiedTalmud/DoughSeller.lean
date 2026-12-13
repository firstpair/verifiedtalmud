import VerifiedTalmud.Catalog

namespace Talmud.DoughSeller
open Catalog
set_option autoImplicit false

def coverage (p : Person) (d b s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (d ∧ b ∧ ¬s)

theorem sale (d b s : Prop) (x : coverage «rabbi-yochanan-b-napacha» d b s) : (d ↔ b) ∧ ¬(b → s) := by
  unfold coverage at *
  grind

theorem comparison (d b s u v : Prop) (x : coverage «rabbi-yochanan-b-napacha» d b s) (y : ¬u ∧ v) : ¬(b → u) ∧ ¬(v → s) ∧ ¬(d → u) := by
  unfold coverage at *
  grind

end Talmud.DoughSeller
