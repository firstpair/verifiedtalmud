import VerifiedTalmud.Catalog

namespace Talmud.HonorWithoutMeans
open Catalog
set_option autoImplicit false

def honor (p : Person) (m g h : Prop) := p=«shimon-bar-yochai» ∧ ((g ↔ m) ∧ h)

theorem difference (m g h : Prop) (x : honor «shimon-bar-yochai» m g h) : (h ∧ ¬g) ↔ ¬m := by
  unfold honor at *
  grind

theorem loss (g h : Prop) (x : honor «shimon-bar-yochai» True g h) : honor «shimon-bar-yochai» False (¬g) h ∧ ¬honor «shimon-bar-yochai» False g (¬h) := by
  unfold honor at *
  grind

end Talmud.HonorWithoutMeans
