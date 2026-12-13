import VerifiedTalmud.Catalog

namespace Talmud.SprinklingDate
open Catalog
set_option autoImplicit false

def precedent (p : Person) (d : Nat) (v : Prop) := p=«rav-chisda» ∧ ((d=10 ∧ ¬v) ∨ (d=11 ∧ v))

theorem dated (d : Nat) (v : Prop) (x : precedent «rav-chisda» d v) : (v ↔ d>10) ∧ (¬v ↔ d<11) := by
  unfold precedent at *
  grind

theorem distinction (d : Nat) (v : Prop) (x : precedent «rav-chisda» d v) : ¬precedent «rav-chisda» d (¬v) ∧ ¬precedent «rav-chisda» (d+1) v := by
  unfold precedent at *
  grind

end Talmud.SprinklingDate
