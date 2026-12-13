import VerifiedTalmud.Catalog

namespace Talmud.GuardedShovel
open Catalog
set_option autoImplicit false

def exposure (p : Person) (s t : Prop) := p=«rava» ∧ s ∧ (t → ¬s)

theorem consistent (s t : Prop) : exposure «rava» s t ↔ s ∧ ¬t := by
  unfold exposure at *
  grind

theorem failure (s t : Prop) (x : exposure «rava» s t) (u : Prop) : (u → t) ↔ ¬u := by
  unfold exposure at *
  grind

end Talmud.GuardedShovel
