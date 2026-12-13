import VerifiedTalmud.Catalog

namespace Talmud.SpoilingStarter
open Catalog
set_option autoImplicit false

def starter (p : Person) (t s b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((t → s) ∧ (s → ¬b))

theorem timing (t s b : Prop) (x : starter «rabbi-yochanan-b-napacha» t s b) : (t → ¬b) ∧ (b → ¬s ∧ ¬t) := by
  unfold starter at *
  grind

theorem limits (t s b : Prop) (x : starter «rabbi-yochanan-b-napacha» t s b) : (¬s → ¬t) ∧ starter «rabbi-yochanan-b-napacha» False False (¬b) := by
  unfold starter at *
  grind

end Talmud.SpoilingStarter
