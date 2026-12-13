import VerifiedTalmud.Catalog

namespace Talmud.DreamTriads
open Catalog
set_option autoImplicit false

def verses (p : Person) (t r s n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (t=3 ∧ r=3 ∧ s=3 ∧ n=t+r+s)

theorem total (t r s n : Nat) (h : verses «rabbi-yochanan-b-napacha» t r s n) : n=9 ∧ n-t=2*t := by
  unfold verses at *
  grind

theorem replace (t r s n k : Nat) (h : verses «rabbi-yochanan-b-napacha» t r s n) : (t+k+(r-k)+s=n ∧ ¬verses «rabbi-yochanan-b-napacha» (t+k) (r-k) s n) ↔ 0<k ∧ k≤3 := by
  unfold verses at *
  grind

end Talmud.DreamTriads
