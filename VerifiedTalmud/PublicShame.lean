import VerifiedTalmud.Catalog

namespace Talmud.PublicShame
open Catalog
set_option autoImplicit false

def reply (speaker : Person) (a s p : Prop) := speaker=«king-david» ∧ ((a → s) ∧ (p → ¬s))

theorem contrast (a s p : Prop) (x : reply «king-david» a s p) : ¬(a ∧ p) ∧ (a ∨ p → (a ↔ s)) := by
  unfold reply at *
  grind

theorem limits (a p : Prop) : (reply «king-david» a True p ∧ reply «king-david» a False p) ↔ ¬a ∧ ¬p := by
  unfold reply at *
  grind

end Talmud.PublicShame
