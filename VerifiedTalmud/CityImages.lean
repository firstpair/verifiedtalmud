import VerifiedTalmud.Catalog

namespace Talmud.CityImages
open Catalog

/- SOURCE: Avodah Zarah 41a:1–3.
MODELING: Compare the first report and correction of Rabba’s location of the dispute. Model whether the selected setting is disputed. -/

def cityImages (p : Person) (corrected : Prop) (urban : Prop) := p=«rabbah-b-nachmani» ∧ ((corrected ↔ urban))

theorem criterion (urban : Prop) : ¬(cityImages «rabbah-b-nachmani» True urban ∧ cityImages «rabbah-b-nachmani» False urban) := by
  unfold cityImages at *
  grind

theorem consequence (corrected : Prop) (urban : Prop) : cityImages «rabbah-b-nachmani» corrected urban ↔ cityImages «rabbah-b-nachmani» (¬corrected) (¬urban) := by
  unfold cityImages at *
  grind

end Talmud.CityImages
