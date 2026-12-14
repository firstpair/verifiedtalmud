import VerifiedTalmud.Catalog

namespace Talmud.PresenceAndResidence
open Catalog

/- SOURCE: Shabbat 33a:4.
MODELING: Read the closing homily as an implication about residence and Presence under pollution. Neither converse is assumed. -/

def warning (polluted : Prop) (resident : Prop) (presence : Prop) := polluted → ¬resident ∧ ¬presence

theorem counterevidence (polluted : Prop) (resident : Prop) (presence : Prop) : warning polluted resident presence → (resident ∨ presence) → ¬polluted := by
  unfold warning at *
  grind

theorem limitsOfReversal (resident : Prop) (presence : Prop) : ¬resident → ¬presence → warning True resident presence ∧ warning False resident presence := by
  unfold warning at *
  grind

end Talmud.PresenceAndResidence
