import VerifiedTalmud.Catalog

namespace Talmud.BrideWindow
open Catalog
set_option autoImplicit false

/- Model only the king and the bride grounds for washing the face.
   Day zero is the start of the first day. -/
def ground (reporter : Person) (royal : Prop) (elapsed : Nat) :=
  reporter = «rabbi-hananyah-b-teradyon» ∧ (royal ∨ elapsed < 30)

theorem change (royal : Prop) (t k : Nat) :
    ground «rabbi-hananyah-b-teradyon» royal t ∧
      ¬ground «rabbi-hananyah-b-teradyon» royal (t+k) ↔
    ¬royal ∧ t < 30 ∧ 30-t ≤ k := by
  unfold ground
  by_cases h : royal
  · simp [h]
  · simp [h]
    omega

theorem remaining (t : Nat) :
    ∀ k, ground «rabbi-hananyah-b-teradyon» False (t+k) ↔ k < 30-t := by
  intro k
  simp [ground]
  omega

theorem evidence (royal : Prop) (t : Nat)
    (h : ground «rabbi-hananyah-b-teradyon» royal t) (late : t ≥ 30) : royal :=
  h.2.resolve_right (by omega)

end Talmud.BrideWindow
