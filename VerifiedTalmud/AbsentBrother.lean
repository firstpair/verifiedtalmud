import VerifiedTalmud.Catalog

namespace Talmud.AbsentBrother
open Catalog
set_option autoImplicit false

def cedePart (p : Person) (h x y : Nat) := p=«shmuel-(amora)» ∧ (x≤h ∧ y≤h ∧ h-x=x+y ∧ h-y=x+y)

theorem equal (h x y : Nat) (q : cedePart «shmuel-(amora)» h x y) : x=y ∧ h=3*x ∧ 2*h=3*(x+y) := by
  unfold cedePart at *
  grind

theorem integral (h : Nat) : (∃ x y, cedePart «shmuel-(amora)» h x y) ↔ h % 3=0 := by
  constructor
  · rintro ⟨x,y,hx⟩
    have hh := equal h x y hx
    omega
  · intro q
    refine ⟨h/3,h/3,?_⟩
    unfold cedePart
    grind

end Talmud.AbsentBrother
