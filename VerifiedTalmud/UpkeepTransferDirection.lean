import VerifiedTalmud.Catalog

namespace Talmud.UpkeepTransferDirection
open Catalog
set_option autoImplicit false

def transfer (a s b : Prop) := (b ↔ a ∨ s)

theorem asymmetry (a s b : Prop) (x : transfer a s b) : (b ∧ ¬a ↔ s ∧ ¬a) ∧ (a → b) := by
  unfold transfer at *
  grind

theorem stable (a s b : Prop) (x : transfer a s b) : transfer b s b ∧ (¬b → ¬a ∧ ¬s) := by
  unfold transfer at *
  grind

end Talmud.UpkeepTransferDirection
