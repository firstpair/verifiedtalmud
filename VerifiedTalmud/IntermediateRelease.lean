import VerifiedTalmud.Catalog

namespace Talmud.IntermediateRelease
open Catalog
set_option autoImplicit false

def effect (w g : Prop) := ((w ∧ g) ∨ (¬w ∧ ¬g))

theorem inversion (w g : Prop) (h : effect w g) : ¬effect (¬w) g ∧ effect (¬w) (¬g) := by
  unfold effect at *
  grind

theorem partialCase (w g : Prop) (h : ¬w) (x : ¬effect w g) : g ∧ effect True g := by
  unfold effect at *
  grind

end Talmud.IntermediateRelease
