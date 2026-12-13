import VerifiedTalmud.Catalog

namespace Talmud.FerryInference
open Catalog
set_option autoImplicit false

def explained (p : Person) (d f o : Prop) := p=«shmuel-(amora)» ∧ (d ∨ f) ∧ (d ∨ o)

theorem alternatives (f o : Prop) : explained «shmuel-(amora)» False f o ↔ f ∧ o := by
  unfold explained at *
  grind

theorem force (d f o : Prop) (a : explained «shmuel-(amora)» d f o) (h : ¬d ∨ ¬f) : (d ↔ ¬f) ∧ (¬d → o) := by
  unfold explained at *
  grind

end Talmud.FerryInference
