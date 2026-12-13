import VerifiedTalmud.Catalog

namespace Talmud.LayTribunal
open Catalog
set_option autoImplicit false

def panel (p : Person) (e l : Nat) := p=«rav-nachman-b-yaakov» ∧ 3≤e+l

theorem gap (e l : Nat) : (2≤e+l ∧ ¬panel «rav-nachman-b-yaakov» e l) ↔ e+l=2 := by
  unfold panel at *
  grind

theorem replace (e l : Nat) (h : panel «rav-nachman-b-yaakov» e l) (d : Nat) (x : d≤e) : panel «rav-nachman-b-yaakov» (e-d) (l+d) ∧ panel «rav-nachman-b-yaakov» 0 (e+l) := by
  unfold panel at *
  grind

end Talmud.LayTribunal
