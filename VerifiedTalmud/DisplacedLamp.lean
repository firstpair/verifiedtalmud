import VerifiedTalmud.Catalog

namespace Talmud.DisplacedLamp
open Catalog
set_option autoImplicit false

def handling (p : Person) (t l : Prop) := p=«rabbi-meir» ∧ ¬t ∧ ¬l ∨ p=«shimon-bar-yochai» ∧ t ∧ l

theorem exclude (t l : Prop) (x : t) (y : ¬l) : ¬ handling «rabbi-meir» t l ∧ ¬ handling «shimon-bar-yochai» t l := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold handling at *
  grind

theorem classify (t l : Prop) : (handling «rabbi-meir» t l ∨ handling «shimon-bar-yochai» t l) ↔ (t ↔ l) := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold handling at *
  grind

end Talmud.DisplacedLamp
