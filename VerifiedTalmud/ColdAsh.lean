import VerifiedTalmud.Catalog

namespace Talmud.ColdAsh
open Catalog
set_option autoImplicit false

def storage (p : Person) (b s : Prop) := p=«rabbi-yannai» ∧ (b ∧ ¬s)

theorem contrast (b s : Prop) : (storage «rabbi-yannai» b s ∧ ¬storage «rabbi-yannai» b True) ↔ b ∧ ¬s := by
  unfold storage at *
  grind

theorem diagnosis (b s : Prop) (x : ¬storage «rabbi-yannai» b s) : (b → s) ∧ (¬s → ¬b) ∧ ¬storage «rabbi-yannai» False s := by
  unfold storage at *
  grind

end Talmud.ColdAsh
