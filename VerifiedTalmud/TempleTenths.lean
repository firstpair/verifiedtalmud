import VerifiedTalmud.Catalog

namespace Talmud.TempleTenths
open Catalog
set_option autoImplicit false

def measured (p : Person) (heap level halves : Nat) :=
  if p = «rabbi-meir» then 2*heap+2*level+halves else 0

theorem redistribution (a b c d h : Nat) :
    measured «rabbi-meir» a b h = measured «rabbi-meir» c d h ↔ a+b = c+d := by
  simp [measured]
  omega

theorem detect_half (a b h : Nat) :
    measured «rabbi-meir» a b h % 2 = h % 2 := by
  simp [measured]
  omega

end Talmud.TempleTenths
