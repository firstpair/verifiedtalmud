import VerifiedTalmud.Catalog

namespace Talmud.ClodConcern
open Catalog
set_option autoImplicit false

def supply (p : Person) (c : Prop) (d i f : Nat) := p=«rabbi-yirmeyah» ∧ (f≤d ∨ (¬c ∧ f≤d+i))

theorem diverge (d i f : Nat) : (¬ supply «rabbi-yirmeyah» True d i f ∧ supply «rabbi-yirmeyah» False d i f) ↔ d<f ∧ f≤d+i := by
  unfold supply at *
  grind

theorem unaffected (c : Prop) (d i f : Nat) (x : ¬ supply «rabbi-yirmeyah» c d i f) : (supply «rabbi-yirmeyah» c d (i+1) f ↔ ¬c ∧ f=d+i+1) := by
  unfold supply at *
  grind

end Talmud.ClodConcern
