import VerifiedTalmud.Catalog

namespace Talmud.DiscipleDistance
open Catalog
set_option autoImplicit false

def report (p : Person) (u e : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (u=3 ∧ e=0)

theorem distinction (u e : Nat) (h : report «rabbi-yochanan-b-napacha» u e) : e<u ∧ u-e=3 := by
  unfold report at *
  grind

theorem travel (u e r : Nat) (x : report «rabbi-yochanan-b-napacha» u e) (a : u≤e+r) : 3≤r ∧ (r=3 ↔ r+e=u) := by
  unfold report at *
  grind

end Talmud.DiscipleDistance
