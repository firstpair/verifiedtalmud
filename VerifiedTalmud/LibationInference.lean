import VerifiedTalmud.Catalog

namespace Talmud.LibationInference
open Catalog
set_option autoImplicit false

def bridge (w a v : Prop) := (w ∧ (v ↔ a ∧ w))

theorem discriminator (w a u b v : Prop) (x : bridge w a u) (y : bridge w b v) : (¬(u ↔ v) ↔ ¬(a ↔ b)) ∧ w := by
  unfold bridge at *
  grind

theorem not_wine (w a v : Prop) (x : bridge w a v) : bridge w (¬a) (¬v) ∧ ¬(bridge (¬w) a v) := by
  unfold bridge at *
  grind

end Talmud.LibationInference
