import VerifiedTalmud.Catalog

namespace Talmud.EachNeighbor
open Catalog
set_option autoImplicit false

def waiver (p : Person) (n : Nat) := p=«rabbah-b-nachmani» ∧ n=4

theorem complete (n k : Nat) (a : n+k≤4) : waiver «rabbah-b-nachmani» (n+k) ↔ 4-n=k := by
  unfold waiver at *
  grind

theorem duplicate (n k : Nat) (x : waiver «rabbah-b-nachmani» (n+k)) (h : 0<k) : ¬waiver «rabbah-b-nachmani» n ∧ n<4 := by
  unfold waiver at *
  grind

end Talmud.EachNeighbor
