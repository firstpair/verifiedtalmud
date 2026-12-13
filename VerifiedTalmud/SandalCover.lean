import VerifiedTalmud.Catalog

namespace Talmud.SandalCover
open Catalog
set_option autoImplicit false

def walking (p : Person) (d u : Prop) := p=«rabbi-akiva» ∧ (d ∨ u)

theorem usage (d u : Prop) : (walking «rabbi-akiva» d u ∧ ¬ walking «rabbi-akiva» d False) ↔ u ∧ ¬d := by
  unfold walking at *
  grind

theorem agreement (d u : Prop) : (walking «rabbi-akiva» d u ↔ d) ↔ (u → d) := by
  unfold walking at *
  grind

end Talmud.SandalCover
