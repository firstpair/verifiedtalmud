import VerifiedTalmud.Catalog

namespace Talmud.WellSuitability
open Catalog
set_option autoImplicit false

def allowed (p : Person) (h a w : Prop) := p=«shmuel-(amora)» ∧ (h ∧ (a ∨ w))

theorem width (h a : Prop) : (allowed «shmuel-(amora)» h a True ∧ ¬ allowed «shmuel-(amora)» h a False) ↔ h ∧ ¬a := by
  unfold allowed at *
  grind

theorem animal (h w : Prop) : (allowed «shmuel-(amora)» h True w ∧ ¬ allowed «shmuel-(amora)» h False w) ↔ h ∧ ¬w := by
  unfold allowed at *
  grind

end Talmud.WellSuitability
