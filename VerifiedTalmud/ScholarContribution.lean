import VerifiedTalmud.Catalog

namespace Talmud.ScholarContribution
open Catalog

/- SOURCE: Bava Metzia 108a:4–5.
MODELING: Model financial participation for the wall or excavation under Rav Yehuda's statement, with the crowd qualification applying only to excavation. Assess a scholar against an ordinary resident. -/

def assess (p : Person) (wall : Prop) (crowd : Prop) (scholar : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (¬scholar ∨ ¬wall ∧ ¬crowd)

theorem jointObligation (wall : Prop) (crowd : Prop) : (assess «rav-yehudah-b-yechezkel» wall crowd True ∧ assess «rav-yehudah-b-yechezkel» wall crowd False) ↔ ¬wall ∧ ¬crowd := by
  unfold assess at *
  grind

theorem modeSensitivity (wall : Prop) (scholar : Prop) : ¬(assess «rav-yehudah-b-yechezkel» wall True scholar ↔ assess «rav-yehudah-b-yechezkel» wall False scholar) ↔ scholar ∧ ¬wall := by
  unfold assess at *
  grind

end Talmud.ScholarContribution
