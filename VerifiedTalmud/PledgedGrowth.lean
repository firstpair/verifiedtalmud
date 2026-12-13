import VerifiedTalmud.Catalog

namespace Talmud.PledgedGrowth
open Catalog
set_option autoImplicit false

def exceeds (p : Person) (n : Nat) := p=«rav-yosef-b-chiyya» ∧ (600000<n)

theorem units (q r : Nat) (h : r<10000) : exceeds «rav-yosef-b-chiyya» (10000*q+r) ↔ 60<q ∨ q=60 ∧ 0<r := by
  unfold exceeds at *
  grind

theorem remove (n k : Nat) (x : exceeds «rav-yosef-b-chiyya» n) : (exceeds «rav-yosef-b-chiyya» (n-k) ↔ k<n-600000) ∧ ¬ exceeds «rav-yosef-b-chiyya» 600000 := by
  unfold exceeds at *
  grind

end Talmud.PledgedGrowth
