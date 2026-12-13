import VerifiedTalmud.Catalog

namespace Talmud.AdjoiningPrecepts
open Catalog
set_option autoImplicit false

def override (p : Person) (d a c : Prop) := p=«rabbi-yonah» ∧ ((d → (a ∨ c)))

theorem difference (a c : Prop) : ¬override «rabbi-yonah» True a c ↔ ¬a ∧ ¬c := by
  unfold override at *
  grind

theorem completion (d a : Prop) : (override «rabbi-yonah» d a True ∧ ¬override «rabbi-yonah» d a False) ↔ d ∧ ¬a := by
  unfold override at *
  grind

end Talmud.AdjoiningPrecepts
