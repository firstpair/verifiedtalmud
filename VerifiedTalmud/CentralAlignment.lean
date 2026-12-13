import VerifiedTalmud.Catalog

namespace Talmud.CentralAlignment
open Catalog
set_option autoImplicit false

def centered (p : Person) (l r : Nat) := p=«rabbi-yehudah-b-ilai» ∧ l=r ∧ l+10+r=32

theorem margin (l r : Nat) (h : centered «rabbi-yehudah-b-ilai» l r) : l=11 ∧ r=11 := by
  unfold centered at *
  grind

theorem wider (l r x y : Nat) (h : centered «rabbi-yehudah-b-ilai» l r) (j : x=y) (k : x+20+y=32) : x+5=l ∧ y+5=r ∧ 4<x := by
  unfold centered at *
  grind

end Talmud.CentralAlignment
