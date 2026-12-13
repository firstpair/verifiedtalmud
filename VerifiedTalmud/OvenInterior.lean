import VerifiedTalmud.Catalog

namespace Talmud.OvenInterior
open Catalog
set_option autoImplicit false

def reduced (p : Person) (h d : Nat) := p=«rabbi-meir» ∧ h-d<4

theorem minimum (h d : Nat) (x : 4≤h) : reduced «rabbi-meir» h d ↔ h-3≤d := by
  unfold reduced at *
  grind

theorem staged (h a b : Nat) : (¬reduced «rabbi-meir» h a ∧ reduced «rabbi-meir» h (a+b)) ↔ a+4≤h ∧ h<a+b+4 := by
  unfold reduced at *
  grind

end Talmud.OvenInterior
