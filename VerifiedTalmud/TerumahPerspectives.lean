import VerifiedTalmud.Catalog

namespace Talmud.TerumahPerspectives
open Catalog
set_option autoImplicit false

def permitted (p : Person) (c r : Prop) := p=«shimon-bar-yochai» ∧ (c ∧ r)

theorem agreement (c r : Prop) : (permitted «shimon-bar-yochai» c True ↔ permitted «shimon-bar-yochai» True r) ↔ (c ↔ r) := by
  unfold permitted at *
  grind

theorem reverse (c r : Prop) : (¬permitted «shimon-bar-yochai» c r ∧ permitted «shimon-bar-yochai» True r ∧ ¬permitted «shimon-bar-yochai» c True) ↔ ¬c ∧ r := by
  unfold permitted at *
  grind

end Talmud.TerumahPerspectives
