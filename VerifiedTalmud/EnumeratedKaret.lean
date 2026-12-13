import VerifiedTalmud.Catalog

namespace Talmud.EnumeratedKaret
open Catalog
set_option autoImplicit false

def listSize (p : Person) (a b : Nat) := p=«rav» ∧ a≤33 ∧ b≤3

theorem maximum (a b : Nat) (h : listSize «rav» a b) : a+b≤36 ∧ (a+b=36 ↔ a=33 ∧ b=3) := by
  unfold listSize at *
  grind

theorem deficit (a b : Nat) (h : listSize «rav» a b) : 36-(a+b)=(33-a)+(3-b) := by
  unfold listSize at *
  grind

end Talmud.EnumeratedKaret
