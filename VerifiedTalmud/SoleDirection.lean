import VerifiedTalmud.Catalog

namespace Talmud.SoleDirection
open Catalog
set_option autoImplicit false

def leadership (p : Person) (e c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<e ∧ c=1)

theorem distinction (e c : Nat) (x : leadership «rabbi-yochanan-b-napacha» e c) : c<e+1 ∧ e+1-c=e := by
  unfold leadership at *
  grind

theorem cap (e c j : Nat) (x : leadership «rabbi-yochanan-b-napacha» e c) (h : j+1≤c) : j=0 ∧ j<e := by
  unfold leadership at *
  grind

end Talmud.SoleDirection
