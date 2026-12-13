import VerifiedTalmud.Catalog

namespace Talmud.NameCycles
open Catalog
set_option autoImplicit false

def cycles (p : Person) (y n t : Nat) := p=«rav-nahman-b-yitzhak» ∧ (y=7*n ∧ t=n)

theorem rival (y n t : Nat) (h : cycles «rav-nahman-b-yitzhak» y n t) : (t=2*n ↔ y=0) ∧ y=7*t := by
  unfold cycles at *
  grind

theorem reconstruct (y n t a b : Nat) (h : cycles «rav-nahman-b-yitzhak» y n t) (k : cycles «rav-nahman-b-yitzhak» a b (t+1)) : a=y+7 ∧ b=n+1 := by
  unfold cycles at *
  grind

end Talmud.NameCycles
