import VerifiedTalmud.Catalog

namespace Talmud.SleepUndertaking
open Catalog
set_option autoImplicit false

def collision (p : Person) (n d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 3≤n ∧ d<n

theorem immediate (n : Nat) (h : 3≤n) : collision «rabbi-yochanan-b-napacha» n 0 ∧ collision «rabbi-yochanan-b-napacha» n 2 := by
  unfold collision at *
  grind

theorem remaining (n d k : Nat) (x : collision «rabbi-yochanan-b-napacha» n d) : collision «rabbi-yochanan-b-napacha» n (d+k) ↔ k<n-d := by
  unfold collision at *
  grind

end Talmud.SleepUndertaking
