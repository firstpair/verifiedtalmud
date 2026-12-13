import VerifiedTalmud.Catalog

namespace Talmud.SevenBurnYears
open Catalog
set_option autoImplicit false

def burn (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (0<a ∧ 0<b ∧ a+b=7)

theorem split (a b : Nat) (x : burn «rabbi-yehudah-b-ilai» a b) : (a≤3 ∧ 4≤b) ∨ (b≤3 ∧ 4≤a) := by
  unfold burn at *
  grind

theorem regional (a b : Nat) (x : burn «rabbi-yehudah-b-ilai» a b) : a<7 ∧ b<7 ∧ (a=6 ↔ b=1) := by
  unfold burn at *
  grind

end Talmud.SevenBurnYears
