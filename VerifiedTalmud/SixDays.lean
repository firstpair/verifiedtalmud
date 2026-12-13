import VerifiedTalmud.Catalog

namespace Talmud.SixDays
open Catalog
set_option autoImplicit false

def available (p : Person) (k d : Nat) := p=«abaye» ∧ (k<7 ∧ ((k+7≤7 ∧ d+2=8) ∨ (7<k+7 ∧ d+1=8)))

theorem exceptional (k d : Nat) (a : available «abaye» k d) : (d=6 ↔ k=0) ∧ (d=7 ↔ 0<k) := by
  unfold available at *
  grind

theorem unique (k d l e : Nat) (a : available «abaye» k d) (b : available «abaye» l e) (h : k<l) : d≤e ∧ (d<e ↔ k=0) ∧ e<8 := by
  unfold available at *
  grind

end Talmud.SixDays
