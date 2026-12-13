import VerifiedTalmud.Catalog

namespace Talmud.EyeRecognition
open Catalog
set_option autoImplicit false

def recover (p : Person) (m s f : Prop) := p=«shmuel-(amora)» ∧ (m ∨ s ∧ f)

theorem familiarity (m s : Prop) : (recover «shmuel-(amora)» m s True ∧ ¬ recover «shmuel-(amora)» m s False) ↔ ¬m ∧ s := by
  unfold recover at *
  grind

theorem interchange (s f : Prop) : ((recover «shmuel-(amora)» False s f ↔ recover «shmuel-(amora)» True s f) ↔ s ∧ f) := by
  unfold recover at *
  grind

end Talmud.EyeRecognition
