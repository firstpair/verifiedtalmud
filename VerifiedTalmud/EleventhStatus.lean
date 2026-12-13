import VerifiedTalmud.Catalog

namespace Talmud.EleventhStatus
open Catalog
set_option autoImplicit false

def generation (p : Person) (f v : Prop) := p=«shimon-bar-yochai» ∧ v ∨ p=«rabbi-elazar-b-shimon» ∧ (v ↔ f)

theorem common (f v : Prop) : (generation «shimon-bar-yochai» f v ∧ generation «rabbi-elazar-b-shimon» f v) ↔ f ∧ v := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-elazar-b-shimon» := by decide
  unfold generation at *
  grind

theorem test (f v : Prop) (x : generation «shimon-bar-yochai» f v ∨ generation «rabbi-elazar-b-shimon» f v) (h : ¬v) : ¬f ∧ ¬generation «shimon-bar-yochai» f v := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-elazar-b-shimon» := by decide
  unfold generation at *
  grind

end Talmud.EleventhStatus
