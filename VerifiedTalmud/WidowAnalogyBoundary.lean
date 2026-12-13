import VerifiedTalmud.Catalog

namespace Talmud.WidowAnalogyBoundary
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 1:1:12–13.
MODELING: Compare only the two stated grounds in the widow discussion. The first exclusion extends to a permanent prohibition. Rabbi Yishmael's stated comparison needs both the deliberate and inadvertent features. No inference beyond these analogies. -/

def firstGround (permanent : Prop) := permanent

def secondGround (p : Person) (deliberate : Prop) (inadvertent : Prop) := p=«rabbi-yishmael-b-elisha» ∧ deliberate ∧ inadvertent

theorem missingFeature (permanent : Prop) (deliberate : Prop) (inadvertent : Prop) : firstGround permanent ∧ ¬secondGround «rabbi-yishmael-b-elisha» deliberate inadvertent ↔ permanent ∧ (¬deliberate ∨ ¬inadvertent) := by
  unfold firstGround secondGround at *
  grind

theorem bothAbsent (permanent : Prop) (deliberate : Prop) (inadvertent : Prop) : ¬deliberate → ¬inadvertent → ((firstGround permanent ↔ secondGround «rabbi-yishmael-b-elisha» deliberate inadvertent) ↔ ¬permanent) := by
  unfold firstGround secondGround at *
  grind

end Talmud.WidowAnalogyBoundary
