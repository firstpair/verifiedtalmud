import VerifiedTalmud.Catalog

namespace Talmud.StarCounterexample
open Catalog
set_option autoImplicit false

def influence (p : Person) (d a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬d ∧ ¬a)

theorem partialChange (d a : Prop) (h : ¬d) (x : a) : ¬influence «rabbi-yochanan-b-napacha» d a ∧ influence «rabbi-yochanan-b-napacha» d False := by
  unfold influence at *
  grind

theorem scope (d a : Prop) : (¬influence «rabbi-yochanan-b-napacha» d a ∧ ¬(d ∧ a)) ↔ (d ↔ ¬a) := by
  unfold influence at *
  grind

end Talmud.StarCounterexample
