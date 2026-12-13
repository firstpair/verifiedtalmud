import VerifiedTalmud.Catalog

namespace Talmud.BalsamFormulas
open Catalog

/- SOURCE: Berakhot 43a:17–18.
MODELING: Take the land-specific response as an individual preference raised by Hisda, and the fragrance response as the proposed general wording. Compare content without invalidating alternatives. -/

def individual (p : Person) (landWording : Prop) := p=«rav-yehudah-b-yechezkel» ∧ landWording

def general (p : Person) (fragranceWording : Prop) := p=«rabbi-yochanan-b-napacha» ∧ fragranceWording

theorem distinctModels (landWording : Prop) (fragranceWording : Prop) : (landWording ↔ ¬fragranceWording) → (individual «rav-yehudah-b-yechezkel» landWording ↔ ¬general «rabbi-yochanan-b-napacha» fragranceWording) := by
  unfold individual general at *
  grind

theorem missingGeneralization  : individual «rav-yehudah-b-yechezkel» True ∧ ¬general «rabbi-yochanan-b-napacha» False := by
  unfold individual general at *
  grind

end Talmud.BalsamFormulas
