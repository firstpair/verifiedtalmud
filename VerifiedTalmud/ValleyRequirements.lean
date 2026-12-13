import VerifiedTalmud.Catalog

namespace Talmud.ValleyRequirements
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 9:5:1.
MODELING: Limit the anonymous comparison to preferred terrain, prior work and yoking. Contrast with a hypothetical strict test also excluding blemishes. -/

def valid (worked : Prop) (yoked : Prop) := ¬worked ∧ ¬yoked

def strict (hard : Prop) (worked : Prop) (yoked : Prop) (blemish : Prop) := hard ∧ ¬worked ∧ ¬yoked ∧ ¬blemish

theorem twoIndependentRelaxations (hard : Prop) (worked : Prop) (yoked : Prop) (blemish : Prop) : valid worked yoked ∧ ¬strict hard worked yoked blemish ↔ (¬hard ∨ blemish) ∧ ¬worked ∧ ¬yoked := by
  unfold valid strict at *
  grind

theorem limitsOfImprovingTerrain (worked : Prop) (yoked : Prop) (blemish : Prop) : valid worked yoked → (¬strict True worked yoked blemish ↔ blemish) := by
  unfold valid strict at *
  grind

end Talmud.ValleyRequirements
