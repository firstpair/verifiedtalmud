import VerifiedTalmud.Catalog

namespace Talmud.CoinSurplus
open Catalog
set_option autoImplicit false

def surplus (p : Person) (f g : Prop) := p=«shimon-bar-yochai» ∧ ((f → ¬g) ∧ (¬f → g))

theorem reciprocal (f g : Prop) (h : surplus «shimon-bar-yochai» f g) : (g ↔ ¬f) ∧ (¬g ↔ f) := by
  unfold surplus at *
  grind

theorem contrast (g h : Prop) (x : surplus «shimon-bar-yochai» True g) (y : surplus «shimon-bar-yochai» False h) : (g ∨ h) ∧ ¬(g ∧ h) := by
  unfold surplus at *
  grind

end Talmud.CoinSurplus
