import VerifiedTalmud.Catalog

namespace Talmud.LadderOrientation
open Catalog
set_option autoImplicit false

def exile (p : Person) (a b : Nat) (u : Prop) := p=«shmuel-(amora)» ∧ (u ∧ b<a)

theorem reverse (a b : Nat) (u : Prop) : (exile «shmuel-(amora)» a b u ∨ exile «shmuel-(amora)» b a u) ↔ u ∧ a≠b := by
  unfold exile at *
  grind

theorem composite (a b c : Nat) (u : Prop) (x : exile «shmuel-(amora)» a c u) : exile «shmuel-(amora)» a b u ∨ exile «shmuel-(amora)» b c u := by
  unfold exile at *
  grind

end Talmud.LadderOrientation
