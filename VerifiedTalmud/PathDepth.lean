import VerifiedTalmud.Catalog

namespace Talmud.PathDepth
open Catalog
set_option autoImplicit false

def path (p : Person) (s d b c : Prop) := p=«rabbi-yonah» ∧ ((s ∨ d) ∧ (b ↔ s) ∧ (c ↔ ¬d))

theorem uncertain (s d b c : Prop) (x : path «rabbi-yonah» s d b c) : (b ∧ ¬c ↔ s ∧ d) ∧ (c → b) := by
  unfold path at *
  grind

theorem certainty (s d b c : Prop) (x : path «rabbi-yonah» s d b c) : ((b ↔ c) ↔ ¬(s ∧ d)) := by
  unfold path at *
  grind

end Talmud.PathDepth
