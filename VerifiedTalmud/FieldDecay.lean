import VerifiedTalmud.Catalog

namespace Talmud.FieldDecay
open Catalog
set_option autoImplicit false

def available (d t : Nat) := (d≤t)

theorem duration (d : Nat) (h : 3<d) : ¬ available d 3 ∧ available d d := by
  unfold available at *
  grind

theorem advance (d t k : Nat) (x : ¬ available d t) : available d (t+k) ↔ d-t≤k := by
  unfold available at *
  grind

end Talmud.FieldDecay
