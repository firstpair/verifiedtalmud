import VerifiedTalmud.Catalog

namespace Talmud.IndependentReport
open Catalog
set_option autoImplicit false

def support (p : Person) (i h o : Prop) := p=«abaye» ∧ ((i ∧ ¬h) ∨ o)

theorem confirmation (i h o : Prop) : (support «abaye» i h o ∧ ¬support «abaye» i h False) ↔ o ∧ (¬i ∨ h) := by
  unfold support at *
  grind

theorem scope (i h o : Prop) : (support «abaye» i False o ∧ ¬ support «abaye» i h o) ↔ i ∧ h ∧ ¬o := by
  unfold support at *
  grind

end Talmud.IndependentReport
