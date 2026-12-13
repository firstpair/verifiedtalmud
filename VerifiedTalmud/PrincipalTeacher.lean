import VerifiedTalmud.Catalog

namespace Talmud.PrincipalTeacher
open Catalog
set_option autoImplicit false

def teacher (p : Person) (a n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a+a>n)

theorem exclusive (a b n : Nat) (x : teacher «rabbi-yochanan-b-napacha» a n) (k : a+b≤n) : ¬teacher «rabbi-yochanan-b-napacha» b n ∧ b<a := by
  unfold teacher at *
  grind

theorem change (a n k : Nat) (h : teacher «rabbi-yochanan-b-napacha» a n) : teacher «rabbi-yochanan-b-napacha» a (n+k) ↔ k<a+a-n := by
  unfold teacher at *
  grind

end Talmud.PrincipalTeacher
