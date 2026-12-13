import VerifiedTalmud.Catalog

namespace Talmud.BoundaryConsent
open Catalog
set_option autoImplicit false

def grounds (p : Person) (g o m : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (g ∧ ¬o ∨ ¬g ∧ ¬m)

theorem reported (o m : Prop) : grounds «rabbi-yochanan-b-napacha» True o m ↔ ¬o := by
  unfold grounds at *
  grind

theorem discriminate (o m : Prop) : grounds «rabbi-yochanan-b-napacha» True o m ∧ ¬grounds «rabbi-yochanan-b-napacha» False o m ↔ ¬o ∧ m := by
  unfold grounds at *
  grind

end Talmud.BoundaryConsent
