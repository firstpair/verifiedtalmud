import VerifiedTalmud.Catalog

namespace Talmud.LampRefill
open Catalog
set_option autoImplicit false

def refill (p : Person) (o l n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (l≤o ∧ n=o)

theorem difference (o l n : Nat) (h : refill «rabbi-yochanan-b-napacha» o l n) : n-(o-l)=l ∧ (n=o-l ↔ l=0) := by
  unfold refill at *
  grind

theorem total (o l n : Nat) (h : refill «rabbi-yochanan-b-napacha» o l n) : (o+n=2*o) ∧ (o-l)+n+l=2*o := by
  unfold refill at *
  grind

end Talmud.LampRefill
