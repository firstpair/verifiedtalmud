import VerifiedTalmud.Catalog

namespace Talmud.ColdFoodVersions
open Catalog
set_option autoImplicit false

def objections (p : Person) (h r : Prop) := p=«shmuel-(amora)» ∧ (h ∨ r)

theorem disagreement (h : Prop) : ¬(objections «shmuel-(amora)» h True ↔ objections «shmuel-(amora)» h False) ↔ ¬h := by
  unfold objections at *
  grind

theorem diagnostic (h r : Prop) (x : objections «shmuel-(amora)» h r) (y : ¬objections «shmuel-(amora)» h False) : r ∧ ¬h ∧ ¬objections «shmuel-(amora)» False (¬r) := by
  unfold objections at *
  grind

end Talmud.ColdFoodVersions
