import VerifiedTalmud.Catalog

namespace Talmud.FirstTermBoundary
open Catalog
set_option autoImplicit false

def series (p : Person) (a b c : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a<80 ∧ b<80 ∧ c<80 ∧ 80≤a+b)

theorem restart (a b c : Nat) (x : series «rabbi-yehudah-b-ilai» a b c) : 0<a ∧ 0<b ∧ 80≤a+b+c := by
  unfold series at *
  grind

theorem equalityCase (a b c : Nat) (x : series «rabbi-yehudah-b-ilai» a b c) (y : a+b=80) : (b+c≥80 ↔ a≤c) ∧ b+c<160 := by
  unfold series at *
  grind

end Talmud.FirstTermBoundary
