import VerifiedTalmud.Catalog

namespace Talmud.AnnualProceeds
open Catalog
set_option autoImplicit false

def reserve (p : Person) (m t r : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (t=12*m ∧ r+m=t)

theorem balance (m t r : Nat) (x : reserve «rabbi-yochanan-b-napacha» m t r) : r=11*m ∧ (0<m → m<r) := by
  unfold reserve at *
  grind

theorem risk (m t r k : Nat) (x : reserve «rabbi-yochanan-b-napacha» m t r) : (m+k≤t ↔ k≤r) ∧ (t≤m ↔ m=0) := by
  unfold reserve at *
  grind

end Talmud.AnnualProceeds
