import VerifiedTalmud.Catalog

namespace Talmud.HewnCourses
open Catalog
set_option autoImplicit false

def rowHeight (authority : Person) (height : Nat) :=
  authority = «rabbi-chiyya-b-abba» ∧ 3 * height = 12

theorem raw_gap (h n : Nat) (a : rowHeight «rabbi-chiyya-b-abba» h) :
    n*h < 10 ↔ n ≤ 2 := by
  unfold rowHeight at a
  have : h = 4 := by omega
  subst h
  omega

theorem trim_required (h cuts : Nat) (a : rowHeight «rabbi-chiyya-b-abba» h) :
    2 * (3*h) = 20 + cuts ↔ cuts = 4 := by
  unfold rowHeight at a
  omega

end Talmud.HewnCourses
