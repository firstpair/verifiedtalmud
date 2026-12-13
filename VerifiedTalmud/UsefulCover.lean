import VerifiedTalmud.Catalog

namespace Talmud.UsefulCover
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 4:3:4.
MODELING: Compare a minimal remaining cloth with Zeira's effectiveness proviso and the response that every such covering helps. Keep the after-dark addition distinct from first insulation. -/

def minimal (present : Prop) (allowed : Prop) := allowed ↔ present

def effective (p : Person) (present : Prop) (useful : Prop) (allowed : Prop) := p=«rav-zera» ∧ (allowed ↔ present ∧ useful)

theorem potentialConflict (present : Prop) (useful : Prop) (allowed : Prop) : ¬(minimal present allowed ↔ effective «rav-zera» present useful allowed) ↔ present ∧ ¬useful := by
  unfold minimal effective at *
  grind

theorem replyResolvesDifference (present : Prop) (useful : Prop) (allowed : Prop) : (present → useful) ↔ (minimal present allowed ↔ effective «rav-zera» present useful allowed) := by
  unfold minimal effective at *
  grind

end Talmud.UsefulCover
