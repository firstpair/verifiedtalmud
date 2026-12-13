import VerifiedTalmud.Catalog

namespace Talmud.JudeanWitnesses
open Catalog
set_option autoImplicit false

def attendants (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a+b=2 ∧ 0<a ∧ 0<b)

theorem balance (a b : Nat) (h : attendants «rabbi-yehudah-b-ilai» a b) : a=b ∧ a=1 := by
  unfold attendants at *
  grind

theorem notTotal : ¬attendants «rabbi-yehudah-b-ilai» 2 0 ∧ ¬attendants «rabbi-yehudah-b-ilai» 0 2 ∧ attendants «rabbi-yehudah-b-ilai» 1 1 := by
  unfold attendants at *
  grind

end Talmud.JudeanWitnesses
