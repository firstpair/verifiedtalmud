import VerifiedTalmud.Catalog

namespace Talmud.StoredBarrel
open Catalog
set_option autoImplicit false

def cellar (p : Person) (b d m : Nat) := p=«rabbi-oshaya» ∧ (m≤b ∧ b-d<m)

theorem exposure (b d m : Nat) (h : cellar «rabbi-oshaya» b d m) : 0<d ∧ 0<m ∧ b-m<d := by
  unfold cellar at *
  grind

theorem boundary (b d m : Nat) (h : 0<m) (x : m≤b) : cellar «rabbi-oshaya» b d m ↔ b-m+1≤d := by
  unfold cellar at *
  grind

end Talmud.StoredBarrel
