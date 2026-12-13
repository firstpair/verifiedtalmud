import VerifiedTalmud.Catalog

namespace Talmud.MegillahPrefix
open Catalog
set_option autoImplicit false

def scroll (p : Person) (n w r : Nat) := p=«rav» ∧ (0<n ∧ w=n ∧ 0<r ∧ r≤w)

theorem suffix (n w r : Nat) (x : scroll «rav» n w r) (h : r<n) : 0<w-r ∧ ¬scroll «rav» n r r := by
  unfold scroll at *
  grind

theorem extend (n w r k : Nat) (x : scroll «rav» n w r) : (scroll «rav» n w (r+k) ↔ k≤n-r) ∧ scroll «rav» n w n := by
  unfold scroll at *
  grind

end Talmud.MegillahPrefix
