import VerifiedTalmud.Catalog

namespace Talmud.WageRelease
open Catalog
set_option autoImplicit false

def earlier (p : Person) (i n : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (1≤i ∧ i<n)

theorem increment (i n : Nat) : (earlier «rabbi-yehudah-b-ilai» i (n+1) ∧ ¬earlier «rabbi-yehudah-b-ilai» i n) ↔ i=n ∧ 0<n := by
  unfold earlier at *
  grind

theorem extension (i n k : Nat) (h : earlier «rabbi-yehudah-b-ilai» i n) : earlier «rabbi-yehudah-b-ilai» i (n+k) ∧ i+1≤n ∧ ¬earlier «rabbi-yehudah-b-ilai» n n := by
  unfold earlier at *
  grind

end Talmud.WageRelease
