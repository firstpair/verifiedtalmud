import VerifiedTalmud.Catalog

namespace Talmud.ConditionalTravelReading
open Catalog

/- SOURCE: Nedarim 15b:3.
MODELING: Use exclusive deadlines for the triggering visit before Passover and the resulting benefit restriction until the later festival. Compare equal visit and benefit dates separately. -/

def blocked (visit : Nat) (pesach : Nat) (sukkot : Nat) (benefit : Nat) := visit<pesach ∧ benefit<sukkot

theorem laterRestriction (visit : Nat) (pesach : Nat) (sukkot : Nat) (benefit : Nat) : pesach≤benefit → benefit<sukkot → (blocked visit pesach sukkot benefit ↔ visit<pesach) := by
  unfold blocked at *
  grind

theorem independentEndpoints (pesach : Nat) (sukkot : Nat) (benefit : Nat) : pesach≤benefit → ¬blocked benefit pesach sukkot benefit := by
  unfold blocked at *
  grind

end Talmud.ConditionalTravelReading
