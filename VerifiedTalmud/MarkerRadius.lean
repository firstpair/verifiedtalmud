import VerifiedTalmud.Catalog

namespace Talmud.MarkerRadius
open Catalog
set_option autoImplicit false

def reach (p : Person) (d : Nat) := p=«rabbi-abba» ∧ (d≤50)

theorem change (d k : Nat) (h : reach «rabbi-abba» d) : ¬reach «rabbi-abba» (d+k) ↔ 50-d<k := by
  unfold reach at *
  grind

theorem entry (d k : Nat) (h : ¬reach «rabbi-abba» d) : reach «rabbi-abba» (d-k) ↔ d-50≤k := by
  unfold reach at *
  grind

end Talmud.MarkerRadius
