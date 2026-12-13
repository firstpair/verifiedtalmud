import VerifiedTalmud.Catalog

namespace Talmud.NursingAllowance
open Catalog
set_option autoImplicit false

def adjust (p : Person) (a b u v : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (b<a ∧ u<v)

theorem gap (a b u v : Nat) (h : adjust «rabbi-yochanan-b-napacha» a b u v) : b+u+2≤a+v ∧ (a-b)+(v-u)=a+v-(b+u) := by
  unfold adjust at *
  grind

theorem limit (a b u v : Nat) (h : adjust «rabbi-yochanan-b-napacha» a b u v) (k : a+v=b+u+2) : a=b+1 ∧ v=u+1 := by
  unfold adjust at *
  grind

end Talmud.NursingAllowance
