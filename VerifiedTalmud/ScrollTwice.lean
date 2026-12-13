import VerifiedTalmud.Catalog

namespace Talmud.ScrollTwice
open Catalog
set_option autoImplicit false

def scroll (p : Person) (n d : Nat) := p=«ulla-of-the-city-of-biraa» ∧ (0<n ∧ 0<d)

theorem two (n d : Nat) (h : scroll «ulla-of-the-city-of-biraa» n d) : 2≤n+d ∧ (n+d=2 → n=d) := by
  unfold scroll at *
  grind

theorem shift (n d : Nat) (h : scroll «ulla-of-the-city-of-biraa» n d) : (scroll «ulla-of-the-city-of-biraa» (n-1) (d+1) ↔ 1<n) ∧ ¬scroll «ulla-of-the-city-of-biraa» 0 (n+d) := by
  unfold scroll at *
  grind

end Talmud.ScrollTwice
