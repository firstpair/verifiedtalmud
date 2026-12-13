import VerifiedTalmud.Catalog

namespace Talmud.FastInsertion
open Catalog
set_option autoImplicit false

def insert (p : Person) (g n r : Nat) := p=«rav-zera» ∧ (g<r ∧ r<n)

theorem space (g n r : Nat) (x : insert «rav-zera» g n r) : g+2≤n ∧ 0<r-g ∧ 0<n-r := by
  unfold insert at *
  grind

theorem unique (g n r a : Nat) (x : insert «rav-zera» g n r) (y : insert «rav-zera» g n a) (h : n=g+2) : a=r ∧ r=g+1 := by
  unfold insert at *
  grind

end Talmud.FastInsertion
