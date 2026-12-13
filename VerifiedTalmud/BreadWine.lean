import VerifiedTalmud.Catalog

namespace Talmud.BreadWine
open Catalog
set_option autoImplicit false

def wine (p : Person) (w b z : Nat) := p=«rabbi-akiva» ∧ (0<w ∧ w+b≥z)

theorem critical (w b z : Nat) (q : 0<w) : (wine «rabbi-akiva» w b z ∧ w<z ↔ 0<z-w ∧ z-w≤b) := by
  unfold wine at *
  grind

theorem remove (w b z k : Nat) (x : wine «rabbi-akiva» w b z) (h : w<z) : (wine «rabbi-akiva» w (b-k) z ↔ k≤w+b-z) ∧ 0<b := by
  unfold wine at *
  grind

end Talmud.BreadWine
