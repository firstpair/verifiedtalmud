import VerifiedTalmud.Catalog

namespace Talmud.WheatCap
open Catalog
set_option autoImplicit false

def settle (a b t : Nat) := ((a≤b → t=a) ∧ (b≤a → t=b))

theorem value (a b t : Nat) (x : settle a b t) : t=min a b ∧ t+(b-a)=b := by
  unfold settle at *
  grind

theorem move (a b t k : Nat) (x : settle a b t) : (settle a (b+k) t ↔ k=0 ∨ a≤b) := by
  unfold settle at *
  grind

end Talmud.WheatCap
