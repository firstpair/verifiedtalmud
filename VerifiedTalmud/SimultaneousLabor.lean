import VerifiedTalmud.Catalog

namespace Talmud.SimultaneousLabor
open Catalog
set_option autoImplicit false

def award (p : Person) (d s : Prop) := p=«rabbi-akiva» ∧ (d ↔ s)

theorem unresolved (d : Prop) : award «rabbi-akiva» d True ∧ ¬award «rabbi-akiva» d False ↔ d := by
  unfold award at *
  grind

theorem sensitivity (d s : Prop) (x : award «rabbi-akiva» d s) : ¬award «rabbi-akiva» (¬d) s ∧ award «rabbi-akiva» (¬d) (¬s) := by
  unfold award at *
  grind

end Talmud.SimultaneousLabor
