import VerifiedTalmud.Catalog

namespace Talmud.SolomonProjects
open Catalog
set_option autoImplicit false

def finished (king : Person) (templeStart palaceStart : Nat) :=
  king = «king-solomon» ∧ templeStart + 7 < palaceStart + 13

theorem gap (a b : Nat) :
    finished «king-solomon» a b ↔ a < b+6 := by
  simp [finished]

theorem precedence (a b : Nat) (h : a < b) :
    finished «king-solomon» a b ∧ (b+13)-(a+7) = (b-a)+6 := by
  simp [finished]
  omega

end Talmud.SolomonProjects
