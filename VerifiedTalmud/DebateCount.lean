import VerifiedTalmud.Catalog

namespace Talmud.DebateCount
open Catalog
set_option autoImplicit false

def prepared (p : Person) (a b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 100≤a ∧ 100≤b

theorem total (a b : Nat) (h : prepared «rabbi-yochanan-b-napacha» a b) (x : a+b≤200) : a=100 ∧ b=100 := by
  unfold prepared at *
  grind

theorem oneSided (n : Nat) : ¬prepared «rabbi-yochanan-b-napacha» (100+n) 99 ∧ (0<n → 200≤100+n+99) := by
  unfold prepared at *
  grind

end Talmud.DebateCount
