import VerifiedTalmud.Catalog

namespace Talmud.UnlitLamp
open Catalog
set_option autoImplicit false

def move (p : Person) (e b : Prop) := p=«rabbi-meir» ∧ ¬e ∨ p=«shimon-bar-yochai» ∧ ¬b

theorem gap (e b : Prop) : move «shimon-bar-yochai» e b ∧ ¬move «rabbi-meir» e b ↔ e ∧ ¬b := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold move at *
  grind

theorem common (e b : Prop) (a : b → e) : (move «rabbi-meir» e b ↔ move «shimon-bar-yochai» e b) ↔ (e → b) := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold move at *
  grind

end Talmud.UnlitLamp
