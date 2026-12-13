import VerifiedTalmud.Catalog

namespace Talmud.MixedMajority
open Catalog
set_option autoImplicit false

def mixture (p : Person) (h t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (h=1 ∧ t=h+99)

theorem minority (h t : Nat) (x : mixture «rabbi-yochanan-b-napacha» h t) : t=100 ∧ 2*h<t ∧ t-h=99 := by
  unfold mixture at *
  grind

theorem threshold (h t k : Nat) (x : mixture «rabbi-yochanan-b-napacha» h t) : (2*(h+k)>t+k ↔ k≥99) := by
  unfold mixture at *
  grind

end Talmud.MixedMajority
