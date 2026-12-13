import VerifiedTalmud.Catalog

namespace Talmud.TameLionObjection
open Catalog
set_option autoImplicit false

def prediction (p : Person) (d a b : Prop) := p=«shmuel-(amora)» ∧ ((d → a ∧ b) ∧ a ∧ ¬b)

theorem challenge (d a b : Prop) (h : prediction «shmuel-(amora)» d a b) : ¬d := by
  unfold prediction at *
  grind

theorem isolate : prediction «shmuel-(amora)» False True False ∧ ¬prediction «shmuel-(amora)» True True False := by
  unfold prediction at *
  grind

end Talmud.TameLionObjection
