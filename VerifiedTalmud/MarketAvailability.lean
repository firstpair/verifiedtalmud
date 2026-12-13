import VerifiedTalmud.Catalog

namespace Talmud.MarketAvailability
open Catalog
set_option autoImplicit false

def market (p : Person) (l h : Prop) := p=«rava» ∧ (¬l ∨ h)

theorem divide (h : Prop) : (market «rava» False h ∧ ¬market «rava» True h) ↔ ¬h := by
  unfold market at *
  grind

theorem diagnose (l h : Prop) (x : market «rava» l h) (y : ¬h) : ¬l ∧ ¬market «rava» (¬l) h := by
  unfold market at *
  grind

end Talmud.MarketAvailability
