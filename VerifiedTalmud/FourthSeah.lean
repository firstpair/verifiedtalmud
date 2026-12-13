import VerifiedTalmud.Catalog

namespace Talmud.FourthSeah
open Catalog
set_option autoImplicit false

def surplus (p : Person) (q d s : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (d=4*q ∧ d=3*q+s)

theorem fourth (q d s : Nat) (x : surplus «rabbi-yochanan-b-napacha» q d s) : s=q ∧ d=4*s := by
  unfold surplus at *
  grind

theorem separate (q d s : Nat) (x : surplus «rabbi-yochanan-b-napacha» q d s) : (s=0 ↔ q=0) ∧ (q>0 → 3*q<d ∧ d-s=3*q) := by
  unfold surplus at *
  grind

end Talmud.FourthSeah
