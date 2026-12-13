import VerifiedTalmud.Catalog

namespace Talmud.MisuseDestination
open Catalog
set_option autoImplicit false

def dedicated (p : Person) (t a : Nat) := p=«levi-b-sisi» ∧ (0<t ∧ a=t)

theorem outside (t a x : Nat) (g : dedicated «levi-b-sisi» t a) (h : a+x=t) : x=0 ∧ 0<a := by
  unfold dedicated at *
  grind

theorem pool (t a x b : Nat) (h : a≤t) (k : b≤x) (u : 0<t) (v : 0<x) : dedicated «levi-b-sisi» (t+x) (a+b) ↔ dedicated «levi-b-sisi» t a ∧ dedicated «levi-b-sisi» x b := by
  unfold dedicated at *
  grind

end Talmud.MisuseDestination
