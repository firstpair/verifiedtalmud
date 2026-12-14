import VerifiedTalmud.Catalog

namespace Talmud.FlockTextFunction
open Catalog
set_option autoImplicit false

def reading (p : Person) (b d : Prop) := (p=«rabbi-yehudah-b-ilai» ∧ b ∧ ¬d) ∨ (p=«shimon-bar-yochai» ∧ ¬b ∧ d)

theorem allocation (b d : Prop) (h : reading «rabbi-yehudah-b-ilai» b d ∨ reading «shimon-bar-yochai» b d) : (b ↔ ¬d) ∧ (d ↔ reading «shimon-bar-yochai» b d) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold reading at *
  grind

theorem crossed (b d : Prop) : (¬reading «rabbi-yehudah-b-ilai» b d ∧ ¬reading «shimon-bar-yochai» b d) ↔ (b ↔ d) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold reading at *
  grind

end Talmud.FlockTextFunction
