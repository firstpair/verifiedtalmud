import VerifiedTalmud.Catalog

namespace Talmud.CrackedBeam
open Catalog
set_option autoImplicit false

def move (p : Person) (u b : Prop) := p=«shimon-bar-yochai» ∧ (¬u ∨ b)

theorem dispute (u b : Prop) : (move «shimon-bar-yochai» u b ∧ ¬¬u) ↔ u ∧ b := by
  unfold move at *
  grind

theorem timing (b : Prop) : (move «shimon-bar-yochai» False b ↔ move «shimon-bar-yochai» True b) ↔ b := by
  unfold move at *
  grind

end Talmud.CrackedBeam
