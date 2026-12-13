import VerifiedTalmud.Catalog

namespace Talmud.SurvivingAddition
open Catalog
set_option autoImplicit false

def remainsDue (p : Person) (t a : Nat) := if p=«shmuel-(amora)» then t-a else 0

theorem identify (t a : Nat) (h : a≤t) : remainsDue «shmuel-(amora)» t a=0 ↔ t=a := by
  unfold remainsDue at *
  grind

theorem same (t x : Nat) (h : 200≤x) (k : 100≤t) : remainsDue «shmuel-(amora)» t 100=remainsDue «shmuel-(amora)» x 200 ↔ x=t+100 := by
  unfold remainsDue at *
  grind

end Talmud.SurvivingAddition
