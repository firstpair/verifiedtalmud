import VerifiedTalmud.Catalog

namespace Talmud.RelocationOfRabbi
open Catalog
set_option autoImplicit false

def place (p : Person) (t m : Nat) (z : Prop) := p=«rabi» ∧ ((z ↔ m≤t))

theorem order (a b m : Nat) (x : place «rabi» a m False) (y : place «rabi» b m True) : a<b ∧ a<m ∧ m≤b := by
  unfold place at *
  grind

theorem tight (a m : Nat) : (place «rabi» a m False ∧ place «rabi» (a+1) m True) ↔ m=a+1 := by
  unfold place at *
  grind

end Talmud.RelocationOfRabbi
