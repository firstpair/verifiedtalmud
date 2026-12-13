import VerifiedTalmud.Catalog

namespace Talmud.ThreeCookings
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:12:8.
MODELING: The three occurrences are applied to eating, benefit and cooking. Test compliance with all three separately, without inferring independence of actual conduct. -/

def compliant (eating : Prop) (benefit : Prop) (cooking : Prop) := ¬eating ∧ ¬benefit ∧ ¬cooking

theorem literalShortfall (eating : Prop) (benefit : Prop) (cooking : Prop) : ¬cooking ∧ ¬compliant eating benefit cooking ↔ ¬cooking ∧ (eating ∨ benefit) := by
  unfold compliant at *
  grind

theorem remainingProhibition (eating : Prop) (benefit : Prop) (cooking : Prop) : ¬eating → ¬cooking → (compliant eating benefit cooking ↔ ¬benefit) := by
  unfold compliant at *
  grind

end Talmud.ThreeCookings
