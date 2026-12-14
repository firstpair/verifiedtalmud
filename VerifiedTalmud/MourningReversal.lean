import VerifiedTalmud.Catalog

namespace Talmud.MourningReversal
open Catalog
set_option autoImplicit false

def forward (i c h u : Prop) := ((¬i ∧ c ∧ h → u))

theorem same_force (i c h u : Prop) : forward i c h u ↔ (c ∧ ¬i ∧ ¬u → ¬h) := by
  unfold forward at *
  grind

theorem no_decision (i c : Prop) (x : ¬i ∧ c) : ¬(forward i c True False) ∧ forward i c True True ∧ forward i c False False := by
  unfold forward at *
  grind

end Talmud.MourningReversal
