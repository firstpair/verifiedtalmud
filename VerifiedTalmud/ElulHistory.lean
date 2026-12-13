import VerifiedTalmud.Catalog

namespace Talmud.ElulHistory
open Catalog
set_option autoImplicit false

def elul (d : Nat) (i : Prop) := ((d=29 ∨ d=30) ∧ (i → d≠30))

theorem observation (d : Nat) (x : elul d True) : d=29 ∧ d+1=30 := by
  unfold elul at *
  grind

theorem scope (i : Prop) : (elul 30 i ∧ elul 29 i) ↔ ¬i := by
  unfold elul at *
  grind

end Talmud.ElulHistory
