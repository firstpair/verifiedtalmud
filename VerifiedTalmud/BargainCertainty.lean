import VerifiedTalmud.Catalog

namespace Talmud.BargainCertainty
open Catalog
set_option autoImplicit false

def certainty (p : Person) (c v w : Prop) := p=«rabbi-tarfon» ∧ ((v → c) ∧ (w → c))

theorem wager (v w : Prop) (h : certainty «rabbi-tarfon» False v w) : ¬v ∧ ¬w := by
  unfold certainty at *
  grind

theorem limits (v w : Prop) : certainty «rabbi-tarfon» True v w ∧ (certainty «rabbi-tarfon» False v w ↔ ¬(v ∨ w)) := by
  unfold certainty at *
  grind

end Talmud.BargainCertainty
