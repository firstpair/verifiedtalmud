import VerifiedTalmud.Catalog

namespace Talmud.DryMeasureSwap
open Catalog
set_option autoImplicit false

def allocation (p : Person) (a d : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a → d)

theorem swap (a d : Prop) (x : allocation «rabbi-yochanan-b-napacha» a d) (y : ¬d) : ¬a ∧ ¬allocation «rabbi-yochanan-b-napacha» True d := by
  unfold allocation at *
  grind

theorem reciprocal (a d : Prop) (x : allocation «rabbi-yochanan-b-napacha» a d) (y : ¬d) (g : Prop) (z : g ↔ ¬a) : g ∧ ¬a := by
  unfold allocation at *
  grind

end Talmud.DryMeasureSwap
