import VerifiedTalmud.Catalog

namespace Talmud.EphaRemainder
open Catalog
set_option autoImplicit false

def majority (p : Person) (m f : Nat) (e w : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((e ↔ f<m) ∧ (w ↔ m<f))

theorem tie (m f : Nat) (e w : Prop) (x : majority «rabbi-yochanan-b-napacha» m f e w) : (¬e ∧ ¬w ↔ m=f) ∧ ¬(e ∧ w) := by
  unfold majority at *
  grind

theorem stability (m f k : Nat) (e w : Prop) (x : majority «rabbi-yochanan-b-napacha» m f e w) : majority «rabbi-yochanan-b-napacha» (m+k) (f+k) e w ∧ (majority «rabbi-yochanan-b-napacha» f m e w ↔ m=f) := by
  unfold majority at *
  grind

end Talmud.EphaRemainder
