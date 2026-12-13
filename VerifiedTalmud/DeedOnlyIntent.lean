import VerifiedTalmud.Catalog

namespace Talmud.DeedOnlyIntent
open Catalog
set_option autoImplicit false

def reports (p : Person) (d i v r : Prop) := p=«shmuel-(amora)» ∧ ((d → ¬i) ∧ (v → r))

theorem irrevocable (d i v r : Prop) (x : reports «shmuel-(amora)» d i v r) (a : i) (b : ¬r) : ¬d ∧ ¬v := by
  unfold reports at *
  grind

theorem challenge (d : Prop) : (reports «shmuel-(amora)» d True False False ∧ reports «shmuel-(amora)» d False False False) ↔ ¬d := by
  unfold reports at *
  grind

end Talmud.DeedOnlyIntent
