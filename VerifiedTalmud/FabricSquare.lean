import VerifiedTalmud.Catalog

namespace Talmud.FabricSquare
open Catalog
set_option autoImplicit false

def size (p : Person) (w h : Nat) := p=«rava» ∧ 3≤w ∧ 3≤h

theorem repair (w h k : Nat) : size «rava» (w+k) (h+k) ↔ max (3-w) (3-h)≤k := by
  unfold size at *
  grind

theorem area (h : Nat) (x : h≥9) : 1*h≥3*3 ∧ ¬size «rava» 1 h := by
  unfold size at *
  grind

end Talmud.FabricSquare
