import VerifiedTalmud.Catalog

namespace Talmud.QuarterVisibility
open Catalog
set_option autoImplicit false

def visible (p : Person) (s l q : Nat) := p=«rav-zera» ∧ (s≤q ∧ q≤l)

theorem margin (s l q : Nat) (x : visible «rav-zera» s l q) : (q-s)+(l-q)=l-s ∧ s≤l := by
  unfold visible at *
  grind

theorem extremes (s l q k : Nat) (x : visible «rav-zera» s l q) : (visible «rav-zera» (s+k) l q ∧ visible «rav-zera» s (l-k) q ∧ k≤l) ↔ k≤q-s ∧ k≤l-q := by
  unfold visible at *
  grind

end Talmud.QuarterVisibility
