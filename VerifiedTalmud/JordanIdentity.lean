import VerifiedTalmud.Catalog

namespace Talmud.JordanIdentity
open Catalog
set_option autoImplicit false

def exampleLimit (p : Person) (d : Nat) := p=«rabbi-yirmeyah» ∧ (17≤d)

theorem test (d : Nat) (h : exampleLimit «rabbi-yirmeyah» d) : 3<d ∧ 14≤d-3 := by
  unfold exampleLimit at *
  grind

theorem exception (d : Nat) (h : d<17) (e : Nat) : exampleLimit «rabbi-yirmeyah» (d+e) ↔ 17-d≤e := by
  unfold exampleLimit at *
  grind

end Talmud.JordanIdentity
