import VerifiedTalmud.Catalog

namespace Talmud.TitheDough
open Catalog
set_option autoImplicit false

def explanation (p : Person) (o c : Prop) := p=«rabbi-meir» ∧ ¬o ∧ (c ↔ o)

theorem counter (o c : Prop) (a : explanation «rabbi-meir» o c) (u : Prop) (h : u) : ¬(u → c) ∧ ¬(u → o) := by
  unfold explanation at *
  grind

theorem contrast (o c : Prop) (a : explanation «rabbi-meir» o c) (d k : Prop) (h : k ↔ d) : (k ∧ ¬c ↔ d ∧ ¬o) := by
  unfold explanation at *
  grind

end Talmud.TitheDough
