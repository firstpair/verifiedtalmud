import VerifiedTalmud.Catalog

namespace Talmud.TwoResurrectionReadings
open Catalog

/- SOURCE: Pesachim 68a:12–14.
MODELING: Compare the two cited exegetical paths to a shared conclusion. Premises denote accepting each textual analogy, not actual effects of a staff. -/

def pasture (p : Person) (grazing : Prop) (future : Prop) := p=rav ∧ (grazing → future)

def rod (p : Person) (staff : Prop) (future : Prop) := p=«rabbi-yonatan» ∧ (staff → future)

theorem eitherPath (grazing : Prop) (staff : Prop) (future : Prop) : pasture rav grazing future → rod «rabbi-yonatan» staff future → grazing ∨ staff → future := by
  unfold pasture rod at *
  grind

theorem evidenceSeparation (grazing : Prop) (staff : Prop) (future : Prop) : ¬future → ((pasture rav grazing future ↔ rod «rabbi-yonatan» staff future) ↔ (grazing ↔ staff)) := by
  unfold pasture rod at *
  grind

end Talmud.TwoResurrectionReadings
