import VerifiedTalmud.Catalog

namespace Talmud.DryBoundary
open Catalog
set_option autoImplicit false

def saved (p : Person) (i n r : Nat) := p=«rabbi-yochanan-b-napacha» ∧ ((i=2 ∨ i=3) ∧ n=i+1 ∧ (r=if i=3 then n else 0))

theorem threshold (i n r : Nat) (x : saved «rabbi-yochanan-b-napacha» i n r) : (0<r ↔ n=4) ∧ (r=0 ∨ r=n) := by
  unfold saved at *
  grind

theorem jump (i n r m t : Nat) (x : saved «rabbi-yochanan-b-napacha» i n r) (y : saved «rabbi-yochanan-b-napacha» (i+1) m t) : m=n+1 ∧ t=r+4 := by
  unfold saved at *
  grind

end Talmud.DryBoundary
