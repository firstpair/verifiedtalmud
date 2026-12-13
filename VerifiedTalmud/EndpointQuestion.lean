import VerifiedTalmud.Catalog

namespace Talmud.EndpointQuestion
open Catalog

/- SOURCE: Chullin 46a:1–4.
MODELING: Pappa asks about the opening even on an exclusive reading of the boundary. Treat its exceptional inclusion as unresolved. -/

def endpointQuestion (p : Person) (position : Nat) (boundary : Nat) (opening : Prop) := p=«rav-pappa» ∧ (position<boundary ∨ (position=boundary ∧ opening))

theorem criterion (position : Nat) (boundary : Nat) : endpointQuestion «rav-pappa» position boundary True ∧ ¬endpointQuestion «rav-pappa» position boundary False ↔ position=boundary := by
  unfold endpointQuestion at *
  grind

theorem consequence (position : Nat) (boundary : Nat) : endpointQuestion «rav-pappa» position boundary True ↔ endpointQuestion «rav-pappa» position (boundary+1) False := by
  unfold endpointQuestion at *
  grind

end Talmud.EndpointQuestion
