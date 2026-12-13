import VerifiedTalmud.Catalog

namespace Talmud.RoofReplies
open Catalog
set_option autoImplicit false

def obstacles (p : Person) (d k w : Prop) := p=«rabbi-meir» ∧ (d ∨ k ∨ w)

theorem residual (d k w : Prop) (a : ¬d) (b : ¬k) : (obstacles «rabbi-meir» d k w ↔ w) := by
  unfold obstacles at *
  grind

theorem last (d k w : Prop) : (obstacles «rabbi-meir» d k w ∧ ¬obstacles «rabbi-meir» d k False) ↔ ¬d ∧ ¬k ∧ w := by
  unfold obstacles at *
  grind

end Talmud.RoofReplies
