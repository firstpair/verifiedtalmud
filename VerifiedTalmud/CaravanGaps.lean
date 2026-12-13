import VerifiedTalmud.Catalog

namespace Talmud.CaravanGaps
open Catalog
set_option autoImplicit false

def gaps (p : Person) (a b u v : Nat) := p=«rabbi-yose-b-yehudah» ∧ (a<u ∧ b<v)

theorem total (a b u v : Nat) (x : gaps «rabbi-yose-b-yehudah» a b u v) : a+b+2≤u+v ∧ a+b<u+v := by
  unfold gaps at *
  grind

theorem converse (n : Nat) (h : 0<n) : n+0<n+n ∧ ¬gaps «rabbi-yose-b-yehudah» n 0 n n := by
  unfold gaps at *
  grind

end Talmud.CaravanGaps
