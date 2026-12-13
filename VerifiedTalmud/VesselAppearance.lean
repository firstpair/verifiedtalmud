import VerifiedTalmud.Catalog

namespace Talmud.VesselAppearance
open Catalog

/- SOURCE: Sotah 6b:8–9.
MODELING: Pappa distinguishes underlying sanctity from rabbinic treatment after a mistaken designation in a service vessel. Keep the subsequent objection separate. -/

def vesselAppearance (p : Person) (mistake : Prop) (vessel : Prop) (decree : Prop) := p=«rav-pappa» ∧ (¬mistake ∨ (vessel ∧ decree))

theorem criterion (mistake : Prop) (vessel : Prop) : vesselAppearance «rav-pappa» mistake vessel True ∧ ¬vesselAppearance «rav-pappa» mistake vessel False ↔ mistake ∧ vessel := by
  unfold vesselAppearance at *
  grind

theorem consequence (mistake : Prop) (vessel : Prop) (decree : Prop) : ¬vesselAppearance «rav-pappa» mistake vessel decree ↔ mistake ∧ (¬vessel ∨ ¬decree) := by
  unfold vesselAppearance at *
  grind

end Talmud.VesselAppearance
