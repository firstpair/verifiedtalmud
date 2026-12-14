import VerifiedTalmud.Catalog

namespace Talmud.PresenceAtRelease
open Catalog

/- SOURCE: Nedarim 7b:3.
MODELING: Use presence flags at the original imposition and at dissolution respectively. Only Rav's presence condition is tested. -/

def allowed (p : Person) (present : Prop) (release : Prop) := p=rav ∧ (present → release)

theorem reversingAttendance (present : Prop) (release : Prop) : allowed rav present release ∧ allowed rav release present ↔ (present ↔ release) := by
  unfold allowed at *
  grind

theorem composition (present : Prop) (release : Prop) : allowed rav present release → ∀ b : Prop, allowed rav release b → allowed rav present b := by
  unfold allowed at *
  grind

end Talmud.PresenceAtRelease
