import VerifiedTalmud.Catalog

namespace Talmud.BasketSequence
open Catalog
set_option autoImplicit false

def faults (p : Person) (a b : Nat) := p=«rabbi-yose-b-chanina» ∧ (a=1 ∧ b=1+1)

theorem recover (a b : Nat) (h : faults «rabbi-yose-b-chanina» a b) : a+b=3 ∧ b-a=1 := by
  unfold faults at *
  grind

theorem order (a b : Nat) : (faults «rabbi-yose-b-chanina» a b ∨ faults «rabbi-yose-b-chanina» b a) ↔ a+b=3 ∧ a>0 ∧ b>0 := by
  unfold faults at *
  grind

end Talmud.BasketSequence
