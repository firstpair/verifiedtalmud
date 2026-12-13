import VerifiedTalmud.Catalog

namespace Talmud.EarningsDeficit
open Catalog
set_option autoImplicit false

def erosion (p : Person) (m e i : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (e<m+i)

theorem maintenance (m e : Nat) : (erosion «rabbi-yochanan-b-napacha» m e 0 ↔ e<m) ∧ (¬ erosion «rabbi-yochanan-b-napacha» m e 0 ↔ m≤e) := by
  unfold erosion at *
  grind

theorem offset (m e i : Nat) (x : m≤e) : (erosion «rabbi-yochanan-b-napacha» m e i ↔ e-m<i) ∧ ¬ erosion «rabbi-yochanan-b-napacha» m e (e-m) := by
  unfold erosion at *
  grind

end Talmud.EarningsDeficit
