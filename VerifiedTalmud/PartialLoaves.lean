import VerifiedTalmud.Catalog

namespace Talmud.PartialLoaves
open Catalog
set_option autoImplicit false

def holy (p : Person) (s b : Prop) := p=«rabbi-elazar-b-shimon» ∧ s ∧ b

theorem difference (s b : Prop) : s ∧ ¬holy «rabbi-elazar-b-shimon» s b ↔ s ∧ ¬b := by
  unfold holy at *
  grind

theorem both (s b : Prop) (a : s ∨ b) : ¬holy «rabbi-elazar-b-shimon» s b ↔ ¬(s ↔ b) := by
  unfold holy at *
  grind

end Talmud.PartialLoaves
