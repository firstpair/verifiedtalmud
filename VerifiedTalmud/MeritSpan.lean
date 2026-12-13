import VerifiedTalmud.Catalog

namespace Talmud.MeritSpan
open Catalog
set_option autoImplicit false

def span (p : Person) (g k : Nat) := p=«rabbi-shimon-b-elazar» ∧ 0<g ∧ g≤1000*k

theorem strict (g k : Nat) (h : 2≤k) (x : 1000<g) (y : g≤2000) : span «rabbi-shimon-b-elazar» g k ∧ ¬span «rabbi-shimon-b-elazar» g 1 := by
  unfold span at *
  grind

theorem boundary (g k : Nat) : (span «rabbi-shimon-b-elazar» g k ∧ ¬span «rabbi-shimon-b-elazar» (g+1) k) ↔ 0<g ∧ g=1000*k := by
  unfold span at *
  grind

end Talmud.MeritSpan
