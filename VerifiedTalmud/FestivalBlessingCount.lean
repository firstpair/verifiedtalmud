import VerifiedTalmud.Catalog

namespace Talmud.FestivalBlessingCount
open Catalog
set_option autoImplicit false

def count (p : Person) (f l n : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (f≤1 ∧ l≤1 ∧ n=1+f+l)

theorem lighting (f n m : Nat) (x : count «rav-yehudah-b-yechezkel» f 0 n) (y : count «rav-yehudah-b-yechezkel» f 1 m) : m=n+1 ∧ n≤2 := by
  unfold count at *
  grind

theorem ambiguity (f l : Nat) : count «rav-yehudah-b-yechezkel» f l 2 ↔ (f=1 ∧ l=0 ∨ f=0 ∧ l=1) := by
  unfold count at *
  grind

end Talmud.FestivalBlessingCount
