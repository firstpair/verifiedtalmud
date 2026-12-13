import VerifiedTalmud.Catalog

namespace Talmud.JudeanValue
open Catalog
set_option autoImplicit false

/- Value units normalized to one Galilean seah plot. -/
def worth (p : Person) (judah galilee value : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ 5*judah + galilee = value

theorem equal_value (j g a b v : Nat) (x : worth «rabbi-yehudah-b-ilai» j g v)
    (y : worth «rabbi-yehudah-b-ilai» a b v) (h : a ≤ j) :
    b = g + 5*(j-a) := by
  have := x.2
  have e := y.2
  omega

theorem identify (j g a b v : Nat) (x : worth «rabbi-yehudah-b-ilai» j g v)
    (y : worth «rabbi-yehudah-b-ilai» a b v) (same : j+g = a+b) :
    j = a ∧ g = b := by
  have := x.2
  have e := y.2
  omega

theorem possible (total value : Nat) :
    (∃ j g, j+g = total ∧ worth «rabbi-yehudah-b-ilai» j g value) ↔
    total ≤ value ∧ value ≤ 5*total ∧ (value-total)%4 = 0 := by
  constructor
  · rintro ⟨j,g,t,_,eq⟩
    omega
  · intro h
    exact ⟨(value-total)/4,total-(value-total)/4,by omega,rfl,by omega⟩

end Talmud.JudeanValue
