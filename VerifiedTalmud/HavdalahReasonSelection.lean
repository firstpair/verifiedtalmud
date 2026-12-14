import VerifiedTalmud.Catalog

namespace Talmud.HavdalahReasonSelection
open Catalog
set_option autoImplicit false

def choice (y s m : Prop) := ((y → s ∧ m) ∧ (¬y → ¬s ∧ ¬m))

theorem agreement (y s m : Prop) (h : choice y s m) : (s ↔ m) ∧ (s ↔ y) := by
  unfold choice at *
  grind

theorem switch (y s m : Prop) (h : choice y s m) : choice (¬y) (¬s) (¬m) ∧ ¬choice (¬y) s m := by
  unfold choice at *
  grind [Classical.em y]

end Talmud.HavdalahReasonSelection
