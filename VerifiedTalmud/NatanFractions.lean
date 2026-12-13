import VerifiedTalmud.Catalog

namespace Talmud.NatanFractions
open Catalog
set_option autoImplicit false

def pitShare (p : Person) (t m : Nat) := if p=«rabbi-natan-habavli» then 3*t+2*m else 0

theorem shift (t m : Nat) (x : 0<m) : pitShare «rabbi-natan-habavli» (t+1) (m-1)=pitShare «rabbi-natan-habavli» t m+1 := by
  unfold pitShare at *
  grind

theorem reconstruct (t m : Nat) : pitShare «rabbi-natan-habavli» t m-2*(t+m)=t ∧ 3*(t+m)-pitShare «rabbi-natan-habavli» t m=m := by
  unfold pitShare at *
  grind

end Talmud.NatanFractions
