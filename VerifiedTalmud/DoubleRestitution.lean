import VerifiedTalmud.Catalog

namespace Talmud.DoubleRestitution
open Catalog
set_option autoImplicit false

def compensation (p : Person) (a b g r : Nat) := p=«rabbi-shimon-b-lakish» ∧ (g=a+b ∧ r=b)

theorem net (a b g r : Nat) (h : compensation «rabbi-shimon-b-lakish» a b g r) : g-r=a ∧ g≥r := by
  unfold compensation at *
  grind

theorem uniqueness (a b g r k : Nat) (h : compensation «rabbi-shimon-b-lakish» a b g r) : (a+k=g ↔ k=r) ∧ (r=0 ↔ g=a) := by
  unfold compensation at *
  grind

end Talmud.DoubleRestitution
