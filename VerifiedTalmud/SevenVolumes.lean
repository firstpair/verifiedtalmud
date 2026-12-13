import VerifiedTalmud.Catalog

namespace Talmud.SevenVolumes
open Catalog
set_option autoImplicit false

def count (p : Person) (n k : Nat) := p=«rabi» ∧ n=4+k ∧ k≥1

theorem seven (k : Nat) : count «rabi» 7 k ↔ k=3 := by
  unfold count at *
  grind

theorem middle (n l r : Nat) (h : count «rabi» n (l+1+r)) (a : l>0) (b : r>0) : n≥7 ∧ (n=7 ↔ l=1 ∧ r=1) := by
  unfold count at *
  grind

end Talmud.SevenVolumes
