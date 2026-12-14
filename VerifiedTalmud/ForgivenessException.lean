import VerifiedTalmud.Catalog

namespace Talmud.ForgivenessException
open Catalog
set_option autoImplicit false

def scope (p : Person) (d f : Prop) := p=«rava» ∧ (f ↔ ¬d)

theorem remaining (d f : Prop) (h : scope «rava» d f) : (¬f ↔ d) ∧ ¬scope «rava» d (¬f) := by
  unfold scope at *
  grind

theorem separation (d f g h : Prop) (x : scope «rava» d f) (y : scope «rava» g h) : (f≠h ↔ d≠g) ∧ (f → ¬d) := by
  unfold scope at *
  grind

end Talmud.ForgivenessException
