import VerifiedTalmud.Catalog

namespace Talmud.FullPartitions
open Catalog
set_option autoImplicit false

def houses (p : Person) (f n : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (2≤f ∧ n<4)

theorem opposition (f n : Nat) (h : houses «rabbi-yehudah-b-ilai» f n) : ¬(2≤f → 4≤n) ∧ ¬houses «rabbi-yehudah-b-ilai» f 4 := by
  unfold houses at *
  grind

theorem reverse (f n : Nat) (h : houses «rabbi-yehudah-b-ilai» f n) (k : f=n) : (f=2 ∨ f=3) ∧ 0<4-n ∧ 4-n≤2 := by
  unfold houses at *
  grind

end Talmud.FullPartitions
