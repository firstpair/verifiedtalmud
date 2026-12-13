import VerifiedTalmud.Catalog

namespace Talmud.EruvRequest
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 3:2:5.
MODELING: Contrast Eleazar’s eruv request and the voluntary undertaking to tithe, without using age to distinguish the two reports. -/

def eruv (p : Person) (request : Prop) (attend : Prop) := p=«rabbi-elazar-b-pedat» ∧ (request → attend)

def tithe (undertaking : Prop) (attend : Prop) := undertaking → ¬attend

theorem differentDirections (request : Prop) (undertaking : Prop) (attend : Prop) : eruv «rabbi-elazar-b-pedat» request attend → tithe undertaking attend → ¬(request ∧ undertaking) := by
  unfold eruv tithe at *
  grind

theorem decisiveWording (request : Prop) (undertaking : Prop) (attend : Prop) : ¬(request ↔ undertaking) → (eruv «rabbi-elazar-b-pedat» request attend ∧ tithe undertaking attend ↔ (attend ↔ request)) := by
  unfold eruv tithe at *
  grind

end Talmud.EruvRequest
