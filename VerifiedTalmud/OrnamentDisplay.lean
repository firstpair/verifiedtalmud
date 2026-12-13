import VerifiedTalmud.Catalog

namespace Talmud.OrnamentDisplay
open Catalog

/- SOURCE: Shabbat 65a:9–11.
MODELING: Abaye's shared explanation rules out display when removal would embarrass. Compare Shimon ben Elazar's below-net distinction. Treat embarrassment from uncovering as a separate premise. -/

def display (p : Person) (embarrassing : Prop) (shown : Prop) := p=abaye ∧ (embarrassing → ¬shown)

def net (p : Person) (beneath : Prop) (permitted : Prop) := p=«rabbi-shimon-b-elazar» ∧ (permitted ↔ beneath)

theorem noDisplayInPermittedCases (beneath : Prop) (embarrassing : Prop) (shown : Prop) (permitted : Prop) : display abaye embarrassing shown → net «rabbi-shimon-b-elazar» beneath permitted → (beneath → embarrassing) → permitted → ¬shown := by
  unfold display net at *
  grind

theorem converseFails  : display abaye False False ∧ net «rabbi-shimon-b-elazar» False False := by
  unfold display net at *
  grind

end Talmud.OrnamentDisplay
