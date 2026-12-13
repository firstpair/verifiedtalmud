import VerifiedTalmud.Catalog

namespace Talmud.PoliticalChange
open Catalog
set_option autoImplicit false

def change (who : Person) (d p : Prop) := who=«shmuel-(amora)» ∧ ((d → p))

theorem other (d p : Prop) (x : change «shmuel-(amora)» d p) (y : ¬p) : ¬d := by
  unfold change at *
  grind

theorem scope (p : Prop) : (change «shmuel-(amora)» True p ∧ change «shmuel-(amora)» False p) ↔ p := by
  unfold change at *
  grind

end Talmud.PoliticalChange
