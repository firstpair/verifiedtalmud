import VerifiedTalmud.Catalog

namespace Talmud.NestExceptions
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (n c : Nat) := p=«rabbi-yudan» ∧ (n=1 ∧ c=1)

theorem singleNest (n c : Nat) (x : n=1) (y : 0<c) : ¬ exceptional «rabbi-yudan» n c ↔ 1<c := by
  unfold exceptional at *
  grind

theorem singleChick (n c : Nat) (h : 0<n) (k : n≤c) (x : c=1) : exceptional «rabbi-yudan» n c ∧ n=1 := by
  unfold exceptional at *
  grind

end Talmud.NestExceptions
