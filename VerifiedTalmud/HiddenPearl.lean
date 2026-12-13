import VerifiedTalmud.Catalog

namespace Talmud.HiddenPearl
open Catalog
set_option autoImplicit false

def plot (authority : Person) (s t p : Nat) := authority=«rebbi-mattaniah» ∧ (s=1 ∧ 0<p ∧ t≥p)

theorem small (s t p : Nat) (x : plot «rebbi-mattaniah» s t p) (h : 1<p) : s<t ∧ p≤t := by
  unfold plot at *
  grind

theorem unbounded (n : Nat) : plot «rebbi-mattaniah» 1 (n+1) (n+1) ∧ ¬(n+1≤n) := by
  unfold plot at *
  grind

end Talmud.HiddenPearl
