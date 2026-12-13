import VerifiedTalmud.Catalog

namespace Talmud.EarReading
open Catalog
set_option autoImplicit false

def ears (p : Person) (l r : Prop) := p=«rabbi-tanchum» ∧ (l ∧ r)

theorem distinguish (l r : Prop) : ((l ∨ r) ∧ ¬ ears «rabbi-tanchum» l r) ↔ (l ↔ ¬r) := by
  unfold ears at *
  grind

theorem extra (l r : Prop) (h : l ∨ r) : (ears «rabbi-tanchum» l r ↔ (l ↔ r)) ∧ (¬ ears «rabbi-tanchum» l r → ¬(l ↔ r)) := by
  unfold ears at *
  grind

end Talmud.EarReading
