import VerifiedTalmud.Catalog

namespace Talmud.LocalCourts
open Catalog
set_option autoImplicit false

def free (p : Person) (d r : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ d ∧ r

theorem constraint (d r : Prop) (a : d) : ¬free «rabbi-shmuel-b-yitzhak» d r ↔ ¬r := by
  unfold free at *
  grind

theorem locality (d r : Prop) (h : free «rabbi-shmuel-b-yitzhak» d r) : r ∧ ¬free «rabbi-shmuel-b-yitzhak» False r ∧ ¬free «rabbi-shmuel-b-yitzhak» d False := by
  unfold free at *
  grind

end Talmud.LocalCourts
