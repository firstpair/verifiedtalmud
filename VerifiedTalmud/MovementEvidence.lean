import VerifiedTalmud.Catalog

namespace Talmud.MovementEvidence
open Catalog
set_option autoImplicit false

def compatible (p : Person) (l a s : Prop) := p=«mar-b-rav-ashi» ∧ ((a → l ∨ s))

theorem survival (l s : Prop) (x : compatible «mar-b-rav-ashi» l True s) : (¬s → l) ∧ (¬l → s) := by
  unfold compatible at *
  grind

theorem undecided (s : Prop) : (compatible «mar-b-rav-ashi» True True s ∧ compatible «mar-b-rav-ashi» False True s) ↔ s := by
  unfold compatible at *
  grind

end Talmud.MovementEvidence
