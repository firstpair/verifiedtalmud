import VerifiedTalmud.Catalog

namespace Talmud.CompulsoryMoves
open Catalog

/- SOURCE: Ketubot 110b:3–4.
MODELING: For the two directions between city and town, treat loss of amenities and urban hardship as independent objections. The second ground is attributed to Yose son of Hanina. -/

def objections (p : Person) (cityOrigin : Prop) (cityDestination : Prop) (amenities : Prop) (hardship : Prop) := p=«rabbi-yose-b-chanina» ∧ ((cityOrigin ∧ ¬cityDestination ∧ amenities) ∨ (¬cityOrigin ∧ cityDestination ∧ hardship))

theorem twoDirections (amenities : Prop) (hardship : Prop) : objections «rabbi-yose-b-chanina» True False amenities hardship ∧ objections «rabbi-yose-b-chanina» False True amenities hardship ↔ amenities ∧ hardship := by
  unfold objections at *
  grind

theorem noNecessaryRanking (cityOrigin : Prop) (cityDestination : Prop) (amenities : Prop) (hardship : Prop) : amenities → hardship → (objections «rabbi-yose-b-chanina» cityOrigin cityDestination amenities hardship ↔ ¬(cityOrigin ↔ cityDestination)) := by
  unfold objections at *
  grind

end Talmud.CompulsoryMoves
