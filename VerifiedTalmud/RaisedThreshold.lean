import VerifiedTalmud.Catalog

namespace Talmud.RaisedThreshold
open Catalog
set_option autoImplicit false

def place (p : Person) (h w : Nat) := p=«rabbi-meir» ∧ (10≤h ∧ 4≤w)

theorem height (h w k : Nat) : (place «rabbi-meir» (h+k) w ∧ ¬ place «rabbi-meir» h w) ↔ 4≤w ∧ h<10 ∧ 10-h≤k := by
  unfold place at *
  grind

theorem joint (h w k : Nat) : place «rabbi-meir» (h+k) (w+k) ↔ max (10-h) (4-w)≤k := by
  unfold place at *
  grind

end Talmud.RaisedThreshold
