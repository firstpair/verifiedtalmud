import VerifiedTalmud.Catalog

namespace Talmud.OxRadius
open Catalog
set_option autoImplicit false

def beyond (p : Person) (d v : Nat) (m : Prop) := p=«rabbi-oshaya» ∧ ((m ∧ v<d) ∨ (¬m ∧ 50≤d))

theorem atFifty (v : Nat) : (beyond «rabbi-oshaya» 50 v False ∧ ¬beyond «rabbi-oshaya» 50 v True) ↔ 50≤v := by
  unfold beyond at *
  grind

theorem joint (d v : Nat) : (beyond «rabbi-oshaya» d v False ∧ beyond «rabbi-oshaya» d v True) ↔ max 50 (v+1)≤d := by
  unfold beyond at *
  grind

end Talmud.OxRadius
