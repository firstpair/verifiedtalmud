import VerifiedTalmud.Catalog

namespace Talmud.LeanerAward
open Catalog
set_option autoImplicit false

def allocation (p : Person) (a b c : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a≤b ∧ c=a)

theorem average (a b c : Nat) (x : allocation «rabbi-yochanan-b-napacha» a b c) : 2*c≤a+b ∧ (2*c=a+b ↔ a=b) := by
  unfold allocation at *
  grind

theorem shortfall (a b c : Nat) (h : allocation «rabbi-yochanan-b-napacha» a b c) : a+b-2*c=b-a := by
  unfold allocation at *
  grind

end Talmud.LeanerAward
