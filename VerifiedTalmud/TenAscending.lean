import VerifiedTalmud.Catalog

namespace Talmud.TenAscending
open Catalog
set_option autoImplicit false

def together (p : Person) (a b : Nat) := p=«rav-yosef-b-chiyya» ∧ a+b=10 ∧ (a=0 ∨ b=0)

theorem split (a b : Nat) (x : a+b=10) : ¬together «rav-yosef-b-chiyya» a b ↔ 0<a ∧ 0<b := by
  unfold together at *
  grind

theorem reunite (a b k : Nat) (x : a+b=10) (a1 : 0<a) (y : k≤b) : together «rav-yosef-b-chiyya» (a+k) (b-k) ↔ k=b := by
  unfold together at *
  grind

end Talmud.TenAscending
