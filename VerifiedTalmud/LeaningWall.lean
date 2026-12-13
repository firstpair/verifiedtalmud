import VerifiedTalmud.Catalog

namespace Talmud.LeaningWall
open Catalog
set_option autoImplicit false

def rebuild (p : Person) (l s : Prop) := p=«shmuel-(amora)» ∧ (l ∧ s)

theorem narrow (l s : Prop) : (l ∧ ¬rebuild «shmuel-(amora)» l s) ↔ l ∧ ¬s := by
  unfold rebuild at *
  grind

theorem location (l : Prop) : (rebuild «shmuel-(amora)» l True ∧ ¬rebuild «shmuel-(amora)» l False) ↔ l := by
  unfold rebuild at *
  grind

end Talmud.LeaningWall
