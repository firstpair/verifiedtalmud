import VerifiedTalmud.Catalog

namespace Talmud.WagonLink
open Catalog
set_option autoImplicit false

def together (p : Person) (s r q : Nat) := p=«rabbi-shimon-b-elazar» ∧ (s≤r ∧ r+1=q)

theorem departure (s r q : Nat) (h : together «rabbi-shimon-b-elazar» s r q) : s<q ∧ (q=s+1 ↔ r=s) := by
  unfold together at *
  grind

theorem advance (s r q k : Nat) (x : together «rabbi-shimon-b-elazar» s r q) : (together «rabbi-shimon-b-elazar» s (r+k) (q+k)) ∧ (together «rabbi-shimon-b-elazar» s r (q+k) ↔ k=0) := by
  unfold together at *
  grind

end Talmud.WagonLink
