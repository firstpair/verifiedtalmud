import VerifiedTalmud.Catalog

namespace Talmud.TwoVisibilityObjections
open Catalog
set_option autoImplicit false

def compatible (h k a : Prop) := ((a ∧ h → False) ∧ (a ∧ k → False))

theorem clear (h k : Prop) (x : compatible h k True) : ¬h ∧ ¬k := by
  unfold compatible at *
  grind

theorem limit : compatible True False False ∧ compatible False True False ∧ compatible False False False := by
  unfold compatible at *
  grind

end Talmud.TwoVisibilityObjections
