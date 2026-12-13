import VerifiedTalmud.Catalog

namespace Talmud.DedicationTiming
open Catalog
set_option autoImplicit false

def transfer (p : Person) (t a : Prop) := p=«shmuel-(amora)» ∧ (¬t ∨ ¬a)

theorem loss (a : Prop) : (transfer «shmuel-(amora)» False a ∧ ¬transfer «shmuel-(amora)» True a) ↔ a := by
  unfold transfer at *
  grind

theorem publicity (t : Prop) : (transfer «shmuel-(amora)» t True ∧ transfer «shmuel-(amora)» t False) ↔ ¬t := by
  unfold transfer at *
  grind

end Talmud.DedicationTiming
