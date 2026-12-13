import VerifiedTalmud.Catalog

namespace Talmud.TwiceDailyTaunt
open Catalog
set_option autoImplicit false

def occasions (p : Person) (d s n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (d+s+n=40)

theorem bound (d s n : Nat) (x : occasions «rabbi-yochanan-b-napacha» d s n) : 2*d+s≤80 ∧ (2*d+s=80 ↔ d=40) := by
  unfold occasions at *
  grind

theorem paired (d s n k : Nat) (x : occasions «rabbi-yochanan-b-napacha» d s n) (a : 2*d+s=40+k) : k+n=d ∧ k≤d := by
  unfold occasions at *
  grind

end Talmud.TwiceDailyTaunt
