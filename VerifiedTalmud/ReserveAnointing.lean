import VerifiedTalmud.Catalog

namespace Talmud.ReserveAnointing
open Catalog
set_option autoImplicit false

def reserve (p : Person) (r a n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (1≤r ∧ a=1 ∧ n=r+a)

theorem spare (r a n : Nat) (h : reserve «rabbi-yochanan-b-napacha» r a n) : a<n ∧ 2≤n ∧ r=n-1 := by
  unfold reserve at *
  grind

theorem doubling (r a n : Nat) (h : reserve «rabbi-yochanan-b-napacha» r a n) : reserve «rabbi-yochanan-b-napacha» (r+1) a (n+1) ∧ ¬reserve «rabbi-yochanan-b-napacha» r (a+1) (n+1) := by
  unfold reserve at *
  grind

end Talmud.ReserveAnointing
