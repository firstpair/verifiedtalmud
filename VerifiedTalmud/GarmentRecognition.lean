import VerifiedTalmud.Catalog

namespace Talmud.GarmentRecognition
open Catalog
set_option autoImplicit false

def garments (p : Person) (m o : Prop) := p=«rava» ∧ (m ∧ o)

theorem town (m o : Prop) : (garments «rava» m o ∧ ¬garments «rava» (¬m) o) ↔ m ∧ o := by
  unfold garments at *
  grind

theorem observable (m o : Prop) : ¬garments «rava» m o ↔ (m → ¬o) ∧ (o → ¬m) := by
  unfold garments at *
  grind

end Talmud.GarmentRecognition
