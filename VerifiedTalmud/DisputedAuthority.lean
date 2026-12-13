import VerifiedTalmud.Catalog

namespace Talmud.DisputedAuthority
open Catalog

/- SOURCE: Niddah 25a:2–6.
MODELING: Judah HaNasi raises possible dependence on Joshua’s minority opinion, not certainty. Distinguish accepting the first report as minority evidence from deciding the second attribution. -/

def disputedAuthority (p : Person) (firstMinority : Prop) (possible : Prop) (actual : Prop) := p=rabi ∧ ((firstMinority → possible) ∧ (actual → possible))

theorem criterion (possible : Prop) : disputedAuthority rabi True possible False ↔ possible := by
  unfold disputedAuthority at *
  grind

theorem consequence : disputedAuthority rabi True True True ∧ disputedAuthority rabi True True False := by
  unfold disputedAuthority at *
  grind

end Talmud.DisputedAuthority
