import VerifiedTalmud.Catalog

namespace Talmud.HourBoundary
open Catalog
set_option autoImplicit false

def firstYear (p : Person) (cutoff t : Nat) :=
  p = «rava» ∧ t<cutoff

theorem lapse (b t elapsed : Nat) :
    firstYear «rava» b t ∧ ¬firstYear «rava» b (t+elapsed) ↔
      0<b-t ∧ b-t≤elapsed := by
  simp [firstYear]
  omega

theorem within_day (d h : Nat) (ok : h<24) :
    (∃ t, 24*d ≤ t ∧ firstYear «rava» (24*d+h) t ∧
      ¬firstYear «rava» (24*d+h) (t+1) ∧ t+1<24*(d+1)) ↔ 0<h := by
  simp only [firstYear]
  constructor
  · rintro ⟨t,a,b,c,e⟩; omega
  · intro pos; exact ⟨24*d+h-1,by simp; omega⟩

end Talmud.HourBoundary
