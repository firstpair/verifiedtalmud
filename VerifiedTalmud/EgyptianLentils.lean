import VerifiedTalmud.Catalog

namespace Talmud.EgyptianLentils
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 5:3:9.
MODELING: Compare two proposed identification tests. No botanical equivalence of the signs is assumed. -/

def first (sharp : Prop) := sharp

def second (p : Person) (pebbles : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ ¬pebbles

theorem differentClassifications (sharp : Prop) (pebbles : Prop) : ¬(first sharp ↔ second «rabban-shimon-b-gamliel-(ii)» pebbles) ↔ (sharp ↔ pebbles) := by
  unfold first second at *
  grind

theorem twoOmissions (sharp : Prop) (pebbles : Prop) : ¬first sharp ∧ ¬second «rabban-shimon-b-gamliel-(ii)» pebbles ↔ pebbles ∧ ¬sharp := by
  unfold first second at *
  grind

end Talmud.EgyptianLentils
