import VerifiedTalmud.Catalog

namespace Talmud.MortarBalcony
open Catalog
set_option autoImplicit false

def span (p : Person) (s l r : Nat) := p=«rabbi-hananyah-b-akabia» ∧ (s=l+4+r ∧ l≥10 ∧ r≥10)

theorem minimum (s l r : Nat) (x : span «rabbi-hananyah-b-akabia» s l r) : s≥24 ∧ (s=24 ↔ l=10 ∧ r=10) := by
  unfold span at *
  grind

theorem shift (l r : Nat) (x : span «rabbi-hananyah-b-akabia» 24 l r) (d : Nat) (y : d>0) : ¬span «rabbi-hananyah-b-akabia» 24 (l+d) (r-d) := by
  unfold span at *
  grind

end Talmud.MortarBalcony
