import VerifiedTalmud.Catalog

namespace Talmud.RetroactiveScope
open Catalog
set_option autoImplicit false

def scope (p : Person) (s t u v : Prop) := p=«rav-huna» ∧ (s ∧ t ∧ u ∧ ¬v)

theorem distinction (s t u v : Prop) (x : scope «rav-huna» s t u v) : (s ↔ u) ∧ ¬(t ↔ v) := by
  unfold scope at *
  grind

theorem ambiguity (s t u v : Prop) (x : scope «rav-huna» s t u v) : ¬(s ∧ ¬t) ∧ (u ∧ ¬v) ∧ ¬(t → v) := by
  unfold scope at *
  grind

end Talmud.RetroactiveScope
