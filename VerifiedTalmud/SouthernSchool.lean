import VerifiedTalmud.Catalog

namespace Talmud.SouthernSchool
open Catalog
set_option autoImplicit false

def groups (p : Person) (f n : Nat) := p=«rabbi-akiva» ∧ (f=12000*2 ∧ n=5)

theorem ratio (f n : Nat) (h : groups «rabbi-akiva» f n) : f=4800*n ∧ 0<n ∧ n<f := by
  unfold groups at *
  grind

theorem remainder (f n r : Nat) (h : groups «rabbi-akiva» f n) (a : r≤f) : (f-r+n=n ↔ r=f) ∧ (f-r+n≤f ↔ n≤r) := by
  unfold groups at *
  grind

end Talmud.SouthernSchool
