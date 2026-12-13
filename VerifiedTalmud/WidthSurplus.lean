import VerifiedTalmud.Catalog

namespace Talmud.WidthSurplus
open Catalog
set_option autoImplicit false

def uprights (p : Person) (l r : Nat) := p=«rabi» ∧ (3≤l ∧ 3≤r)

theorem minimum (l r : Nat) (h : uprights «rabi» l r) : 6≤l+r ∧ (l+r=6 ↔ l=3 ∧ r=3) := by
  unfold uprights at *
  grind

theorem unbalanced (l r : Nat) (h : l+r=6) : ¬uprights «rabi» l r ↔ l≠r := by
  unfold uprights at *
  grind

end Talmud.WidthSurplus
