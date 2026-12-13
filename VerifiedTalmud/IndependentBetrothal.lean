import VerifiedTalmud.Catalog

namespace Talmud.IndependentBetrothal
open Catalog
set_option autoImplicit false

def route (p : Person) (m d b : Prop) := p=«rabbi-chiyya» ∧ (m ∨ d ∨ b)

theorem alternative (m d b : Prop) (h : ¬m) : route «rabbi-chiyya» m d b ↔ d ∨ b := by
  unfold route at *
  grind

theorem pivotal (d b : Prop) : (route «rabbi-chiyya» True d b ∧ ¬ route «rabbi-chiyya» False d b) ↔ ¬d ∧ ¬b := by
  unfold route at *
  grind

end Talmud.IndependentBetrothal
