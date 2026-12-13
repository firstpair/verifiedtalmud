import VerifiedTalmud.Catalog

namespace Talmud.HairSanctity
open Catalog
set_option autoImplicit false

def hair (p : Person) (h s : Prop) := p=«shmuel-(amora)» ∧ (h ∧ (s → h))

theorem distinction (s : Prop) : hair «shmuel-(amora)» True s ∧ ¬ hair «shmuel-(amora)» False s := by
  unfold hair at *
  grind

theorem needed (h s : Prop) (x : hair «shmuel-(amora)» h s) : ((h → s) ↔ s) ∧ (hair «shmuel-(amora)» h (¬s)) := by
  unfold hair at *
  grind

end Talmud.HairSanctity
