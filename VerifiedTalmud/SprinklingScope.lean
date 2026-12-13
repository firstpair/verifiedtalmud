import VerifiedTalmud.Catalog

namespace Talmud.SprinklingScope
open Catalog
set_option autoImplicit false

def reading (a u g : Prop) := ((a → ¬g) ∧ (u → g))

theorem limit (a u g : Prop) (x : reading a u g) (y : a) : ¬u ∧ ¬g := by
  unfold reading at *
  grind

theorem unresolved : reading True False False ∧ reading False False True := by
  unfold reading at *
  grind

end Talmud.SprinklingScope
