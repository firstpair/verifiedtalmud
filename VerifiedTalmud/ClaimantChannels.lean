import VerifiedTalmud.Catalog

namespace Talmud.ClaimantChannels
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 4:9:1–2.
MODELING: Use the combined claimant requirements in the discussion of Eleazar. All other elements are fixed. -/

def passes (p : Person) (heard sworn : Prop) := p=«rabbi-elazar-b-pedat» ∧ heard ∧ sworn

theorem mixed (h s : Prop) : (h ∨ s) ∧ ¬passes «rabbi-elazar-b-pedat» h s ↔ ¬(h ↔ s) := by
  unfold passes at *
  grind

theorem reverse (h s : Prop) (k : passes «rabbi-elazar-b-pedat» h s) : ¬passes «rabbi-elazar-b-pedat» (¬h) s ∧ ¬passes «rabbi-elazar-b-pedat» h (¬s) := by
  unfold passes at *
  grind

end Talmud.ClaimantChannels
