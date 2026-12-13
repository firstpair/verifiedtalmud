import VerifiedTalmud.Catalog

namespace Talmud.VesselPuzzle
open Catalog
set_option autoImplicit false

def challenge (p : Person) (d : Nat) := p=«rabbi-yitzhak» ∧ d<10

theorem change (d k : Nat) (a : challenge «rabbi-yitzhak» d) : ¬challenge «rabbi-yitzhak» (d+k) ↔ 10-d≤k := by
  unfold challenge at *
  grind

theorem different (d e : Nat) (h : d≤e) : ¬(challenge «rabbi-yitzhak» d ↔ challenge «rabbi-yitzhak» e) ↔ d<10 ∧ 10≤e := by
  unfold challenge at *
  grind

end Talmud.VesselPuzzle
