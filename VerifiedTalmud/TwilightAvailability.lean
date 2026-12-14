import VerifiedTalmud.Catalog

namespace Talmud.TwilightAvailability
open Catalog
set_option autoImplicit false

def access (p : Person) (s t b : Prop) := p=«rabi» ∧ (s ∨ (t ∧ b))

theorem contrast (s b : Prop) : (access «rabi» s True b ∧ ¬access «rabi» s False b) ↔ ¬s ∧ b := by
  unfold access at *
  grind

theorem distinguish (s t : Prop) : (access «rabi» s t True ∧ ¬s) ↔ ¬s ∧ t := by
  unfold access at *
  grind

end Talmud.TwilightAvailability
