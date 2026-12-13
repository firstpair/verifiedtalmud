import VerifiedTalmud.Catalog

namespace Talmud.CabinetReach
open Catalog
set_option autoImplicit false

def blocked (p : Person) (d : Nat) (w r : Prop) := p=«rava» ∧ 4<d ∧ ¬(w ∧ r)

theorem window (d : Nat) (w r : Prop) : (blocked «rava» d w r ∧ ¬blocked «rava» d True r) ↔ 4<d ∧ ¬w ∧ r := by
  unfold blocked at *
  grind

theorem shorten (d n : Nat) (w r : Prop) (x : blocked «rava» d w r) : ¬blocked «rava» (d-n) w r ↔ d-4≤n := by
  unfold blocked at *
  grind

end Talmud.CabinetReach
