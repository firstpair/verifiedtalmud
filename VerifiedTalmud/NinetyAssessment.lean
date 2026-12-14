import VerifiedTalmud.Catalog

namespace Talmud.NinetyAssessment
open Catalog
set_option autoImplicit false

def profile (l m u : Nat) := (l=4*20 ∧ m=100 ∧ u=4*30)

theorem centers (l m u : Nat) (x : profile l m u) : l+u=2*m ∧ l+m=2*90 := by
  unfold profile at *
  grind

theorem thirds (l m u : Nat) (x : profile l m u) : 3*90<2*l+u ∧ 2*l+u<3*m := by
  unfold profile at *
  grind

end Talmud.NinetyAssessment
