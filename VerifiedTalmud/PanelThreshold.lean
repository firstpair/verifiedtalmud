import VerifiedTalmud.Catalog

namespace Talmud.PanelThreshold
open Catalog
set_option autoImplicit false

def enough (p : Person) (n d : Nat) := p=«rav-nachman-b-yaakov» ∧ d+3≤n

theorem loss (n d k : Nat) (x : enough «rav-nachman-b-yaakov» n d) : enough «rav-nachman-b-yaakov» n (d+k) ↔ k≤n-d-3 := by
  unfold enough at *
  grind

theorem alternatives (n d : Nat) (h : d≤n) : (¬enough «rav-nachman-b-yaakov» n d ∧ 2≤n-d ↔ n=d+2) ∧ (enough «rav-nachman-b-yaakov» n d ∧ n-d<5 ↔ n=d+3 ∨ n=d+4) := by
  unfold enough at *
  grind

end Talmud.PanelThreshold
