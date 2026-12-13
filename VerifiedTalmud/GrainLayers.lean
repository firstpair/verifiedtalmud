import VerifiedTalmud.Catalog

namespace Talmud.GrainLayers
open Catalog
set_option autoImplicit false

def absorb (b w u : Prop) := ((b → w ∧ u) ∧ (¬b → ¬w ∧ ¬u))

theorem matching (b w u : Prop) (h : absorb b w u) : w ↔ u := by
  unfold absorb at *
  grind

theorem reversal (b w u i k : Prop) (h : absorb b w u) (x : absorb (¬b) i k) : (w ↔ ¬i) ∧ (u ↔ ¬k) := by
  unfold absorb at *
  grind

end Talmud.GrainLayers
