import VerifiedTalmud.Catalog

namespace Talmud.AcademyPetitions
open Catalog
set_option autoImplicit false

def sequence (a j d : Nat) := (a<j ∧ j<d)

theorem stages (a j d : Nat) (x : sequence a j d) : a+2≤d ∧ d-a=(j-a)+(d-j) := by
  unfold sequence at *
  grind

theorem shortest (a j d : Nat) (x : sequence a j d) (h : d≤a+2) : j=a+1 ∧ d=j+1 := by
  unfold sequence at *
  grind

end Talmud.AcademyPetitions
