import VerifiedTalmud.Catalog

namespace Talmud.ShortenedTime
open Catalog
set_option autoImplicit false

def delay (p : Person) (a w s : Prop) := p=«shimon-bar-yochai» ∧ a ∧ w ∧ s ∨ p=«rabbi-elazar-b-shimon» ∧ s

theorem difference (a w s : Prop) : (delay «rabbi-elazar-b-shimon» a w s ∧ ¬ delay «shimon-bar-yochai» a w s) ↔ s ∧ (¬a ∨ ¬w) := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-elazar-b-shimon» := by decide
  unfold delay at *
  grind

theorem shared (a w s : Prop) (x : delay «shimon-bar-yochai» a w s) : delay «rabbi-elazar-b-shimon» a w s ∧ ¬ delay «shimon-bar-yochai» False w s ∧ delay «rabbi-elazar-b-shimon» False w s := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-elazar-b-shimon» := by decide
  unfold delay at *
  grind

end Talmud.ShortenedTime
