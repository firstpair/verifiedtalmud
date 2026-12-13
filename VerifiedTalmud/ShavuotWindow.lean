import VerifiedTalmud.Catalog

namespace Talmud.ShavuotWindow
open Catalog
set_option autoImplicit false

def festival (f d : Nat) := (f≤2 ∧ d+f=7)

theorem straddle (f d a g k : Nat) (x : festival f d) (y : festival a g) (h : d<k) (z : k<g) : d=5 ∧ k=6 ∧ g=7 ∧ f=2 ∧ a=0 := by
  unfold festival at *
  grind

theorem difference (f d a g : Nat) (x : festival f d) (y : festival a g) : (d<g ↔ a<f) ∧ g-d=f-a := by
  unfold festival at *
  grind

end Talmud.ShavuotWindow
