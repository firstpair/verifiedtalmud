import VerifiedTalmud.Catalog

namespace Talmud.UncertainFather
open Catalog
set_option autoImplicit false

def restrictions (p n i t : Prop) := ((p → ¬i) ∧ (n → ¬t))

theorem joint (i t : Prop) : (restrictions True True i t ↔ restrictions True False i t ∧ restrictions False True i t) ∧ (restrictions True True i t ↔ ¬(i ∨ t)) := by
  unfold restrictions at *
  grind

theorem choice (i t : Prop) : ((restrictions True False i t ∨ restrictions False True i t) ∧ ¬restrictions True True i t) ↔ (i ↔ ¬t) := by
  unfold restrictions at *
  grind

end Talmud.UncertainFather
