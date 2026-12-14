import VerifiedTalmud.Catalog

namespace Talmud.RepugnanceAndBenefit
open Catalog
set_option autoImplicit false

def refund (p : Person) (c v r : Nat) (d : Prop) := p=«rabbi-shimon-b-elazar» ∧ (v≤c ∧ ((d ∧ r=c) ∨ (¬d ∧ r+v=c)))

theorem fullRecovery (c v r : Nat) (d : Prop) (h : refund «rabbi-shimon-b-elazar» c v r d) : (r=c ↔ d ∨ v=0) ∧ r≤c := by
  unfold refund at *
  grind

theorem different (c v r w u : Nat) (h : refund «rabbi-shimon-b-elazar» c v r False) (k : refund «rabbi-shimon-b-elazar» c w u False) (l : v<w) : u<r ∧ r-u=w-v := by
  unfold refund at *
  grind

end Talmud.RepugnanceAndBenefit
