import VerifiedTalmud.Catalog

namespace Talmud.GuarantorSpring
open Catalog
set_option autoImplicit false

def supply (p : Person) (a x b : Nat) := p=«rabbi-pinchas-b-yair» ∧ (a<x ∧ x≤b)

theorem growth (a x b : Nat) (h : supply «rabbi-pinchas-b-yair» a x b) : a<b ∧ x-a≤b-a := by
  unfold supply at *
  grind

theorem change (a b x y : Nat) (h : supply «rabbi-pinchas-b-yair» a x b) (k : supply «rabbi-pinchas-b-yair» a y b) (e : x<y) : y-x<b-a := by
  unfold supply at *
  grind

end Talmud.GuarantorSpring
