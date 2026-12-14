import VerifiedTalmud.Catalog

namespace Talmud.StatutesWordOrder
open Catalog
set_option autoImplicit false

def prior (p : Person) (n f : Prop) := p=«shmuel-(amora)» ∧ (n ∧ f)

theorem token (n : Prop) (h : n) : prior «shmuel-(amora)» n True ∧ ¬prior «shmuel-(amora)» n False := by
  unfold prior at *
  grind

theorem difference (n f : Prop) : (n ∧ ¬prior «shmuel-(amora)» n f) ↔ n ∧ ¬f := by
  unfold prior at *
  grind

end Talmud.StatutesWordOrder
