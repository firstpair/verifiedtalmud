import VerifiedTalmud.Catalog

namespace Talmud.VowIntervention
open Catalog
set_option autoImplicit false

def authority (p : Person) (s h d : Prop) := p=«shmuel-(amora)» ∧ ((s → ¬d) ∧ (¬s ∧ h → d))

theorem sage (s h d : Prop) (k : authority «shmuel-(amora)» s h d) (x : h) : (d ↔ ¬s) ∧ (¬d ↔ s) := by
  unfold authority at *
  grind

theorem limit (s h : Prop) : (authority «shmuel-(amora)» s h True ∧ authority «shmuel-(amora)» s h False) ↔ ¬s ∧ ¬h := by
  unfold authority at *
  grind

end Talmud.VowIntervention
