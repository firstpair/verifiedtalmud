import VerifiedTalmud.Catalog

namespace Talmud.SamsonService
open Catalog
set_option autoImplicit false

def service (p : Person) (y t : Nat) := p=«rav» ∧ ((y=20 ∨ y=22) ∧ t=0)

theorem years (y t : Nat) (h : service «rav» y t) : 20≤y ∧ y≤22 ∧ y≠21 ∧ y-t=y := by
  unfold service at *
  grind

theorem variant (y t u v : Nat) (x : service «rav» y t) (k : service «rav» u v) (j : y<u) : u-y=2 ∧ t=v ∧ y-v=20 := by
  unfold service at *
  grind

end Talmud.SamsonService
