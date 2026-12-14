import VerifiedTalmud.Catalog

namespace Talmud.ImmersionDirection
open Catalog
set_option autoImplicit false

def covers (p : Person) (h s : Prop) := p=«rabbi-yannai» ∧ (h ∧ ¬s)

theorem reverse (h s : Prop) : (covers «rabbi-yannai» h s ∨ covers «rabbi-yannai» s h) ↔ (h ↔ ¬s) := by
  unfold covers at *
  grind

theorem classify (s : Prop) : (¬covers «rabbi-yannai» True s ↔ s) ∧ ¬covers «rabbi-yannai» False s := by
  unfold covers at *
  grind

end Talmud.ImmersionDirection
