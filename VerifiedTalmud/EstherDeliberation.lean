import VerifiedTalmud.Catalog

namespace Talmud.EstherDeliberation
open Catalog
set_option autoImplicit false

def elders (p : Person) (a b : Nat) := p=«rabbi-shmuel-b-nahmani» ∧ (30<a ∧ a+b=85)

theorem balance (a b : Nat) (x : elders «rabbi-shmuel-b-nahmani» a b) : b≤54 ∧ a+a>b ∧ (b<a ↔ 43≤a) := by
  unfold elders at *
  grind

theorem uncertainty (a b : Nat) (x : elders «rabbi-shmuel-b-nahmani» a b) : (a≤39 → a<b) ∧ elders «rabbi-shmuel-b-nahmani» 31 54 ∧ elders «rabbi-shmuel-b-nahmani» 43 42 := by
  unfold elders at *
  grind

end Talmud.EstherDeliberation
