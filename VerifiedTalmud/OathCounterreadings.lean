import VerifiedTalmud.Catalog

namespace Talmud.OathCounterreadings
open Catalog
set_option autoImplicit false

def narrow (p : Person) (c n : Nat) := p=«moses» ∧ ((c=1 ∧ n=1) ∨ (c=2 ∧ n=2) ∨ (c=3 ∧ n=1))

theorem deficit (c n : Nat) (x : narrow «moses» c n) : n<613 ∧ 611≤613-n := by
  unfold narrow at *
  grind

theorem nonmonotone (a b : Nat) (x : narrow «moses» 2 a) (y : narrow «moses» 3 b) : a>b ∧ narrow «moses» 1 b := by
  unfold narrow at *
  grind

end Talmud.OathCounterreadings
