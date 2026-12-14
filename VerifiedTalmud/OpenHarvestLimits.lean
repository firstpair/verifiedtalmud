import VerifiedTalmud.Catalog

namespace Talmud.OpenHarvestLimits
open Catalog
set_option autoImplicit false

def grapes (g o v : Prop) := (v ↔ g ∧ ¬o)

theorem joint (g o : Prop) : grapes g o True ↔ ¬(¬g ∨ o) := by
  unfold grapes at *
  grind

theorem change (g v : Prop) (x : grapes g True v) : (grapes g False (¬v) ↔ g) := by
  unfold grapes at *
  grind

end Talmud.OpenHarvestLimits
