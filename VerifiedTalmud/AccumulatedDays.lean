import VerifiedTalmud.Catalog

namespace Talmud.AccumulatedDays
open Catalog
set_option autoImplicit false

def accumulated (p : Person) (n d m : Nat) := p=«rav-zera» ∧ (m=n+d)

theorem growth (n d m : Nat) (x : accumulated «rav-zera» n d m) : (n<m ↔ d>0) ∧ m-d=n := by
  unfold accumulated at *
  grind

theorem reset (n d m : Nat) (x : accumulated «rav-zera» n d m) : accumulated «rav-zera» 0 d d ∧ m-d=n ∧ (n>0 → ¬accumulated «rav-zera» 0 d m) := by
  unfold accumulated at *
  grind

end Talmud.AccumulatedDays
