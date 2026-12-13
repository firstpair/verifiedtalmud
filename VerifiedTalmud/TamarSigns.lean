import VerifiedTalmud.Catalog

namespace Talmud.TamarSigns
open Catalog
set_option autoImplicit false

def available (p : Person) (a b c t : Nat) := p=«rabbi-elazar-b-pedat» ∧ (a≤t ∧ (t<b ∨ c≤t))

theorem interruption (a b c t : Nat) (y : a≤t) : ¬ available «rabbi-elazar-b-pedat» a b c t ↔ b≤t ∧ t<c := by
  unfold available at *
  grind

theorem recovery (a b c u v : Nat) (x : ¬ available «rabbi-elazar-b-pedat» a b c u) (y : available «rabbi-elazar-b-pedat» a b c v) (h : a≤u) (k : u<v) : b≤u ∧ u<c ∧ c≤v := by
  unfold available at *
  grind

end Talmud.TamarSigns
