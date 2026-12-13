import VerifiedTalmud.Catalog

namespace Talmud.AppointedRecovery
open Catalog
set_option autoImplicit false

def faithful (p : Person) (t a : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (t=a)

theorem compare (t x y : Nat) (u : faithful «rabbi-yochanan-b-napacha» t x) (v : faithful «rabbi-yochanan-b-napacha» t y) : x=y ∧ ¬x<y := by
  unfold faithful at *
  grind

theorem delay (t x k : Nat) (u : faithful «rabbi-yochanan-b-napacha» t x) : faithful «rabbi-yochanan-b-napacha» t (x+k) ↔ k=0 := by
  unfold faithful at *
  grind

end Talmud.AppointedRecovery
