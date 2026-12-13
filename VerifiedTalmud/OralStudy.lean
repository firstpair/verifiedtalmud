import VerifiedTalmud.Catalog

namespace Talmud.OralStudy
open Catalog
set_option autoImplicit false

def vocally (p : Person) (r s : Prop) := p=«shmuel-(amora)» ∧ (r ∧ s)

theorem division (r s : Prop) : ((r ∨ s) ∧ ¬ vocally «shmuel-(amora)» r s) ↔ ¬(r ↔ s) := by
  unfold vocally at *
  grind

theorem combine (r s a b : Prop) (x : ¬ vocally «shmuel-(amora)» r s) (y : ¬ vocally «shmuel-(amora)» a b) (z : vocally «shmuel-(amora)» (r ∨ a) (s ∨ b)) : (r ∧ b) ∨ (a ∧ s) := by
  unfold vocally at *
  grind

end Talmud.OralStudy
