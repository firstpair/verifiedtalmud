import VerifiedTalmud.Catalog

namespace Talmud.OliveAbsorption
open Catalog
set_option autoImplicit false

def absorbs (p : Person) (b f : Prop) := p=«rabbi-yonah» ∧ (b ∨ f)

theorem difference (b f : Prop) : (absorbs «rabbi-yonah» b f ∧ ¬absorbs «rabbi-yonah» (¬b) f) ↔ b ∧ ¬f := by
  unfold absorbs at *
  grind

theorem fluid (b f : Prop) : (absorbs «rabbi-yonah» b f ∧ absorbs «rabbi-yonah» (¬b) f) ↔ f := by
  unfold absorbs at *
  grind

end Talmud.OliveAbsorption
