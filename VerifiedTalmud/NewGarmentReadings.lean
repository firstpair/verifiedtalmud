import VerifiedTalmud.Catalog

namespace Talmud.NewGarmentReadings
open Catalog

/- SOURCE: Sanhedrin 102a:8.
MODELING: Rav Nahman takes the new garment as an image of faultless learning. The alternative points to shared innovation without prior hearing. Do not identify novelty with correctness. -/

def faultless (p : Person) (defect : Prop) := p=«rav-nachman-b-yaakov» ∧ ¬defect

def novel (heard : Prop) (shared : Prop) := shared ∧ ¬heard

theorem whenBothFit (defect : Prop) (heard : Prop) (shared : Prop) : faultless «rav-nachman-b-yaakov» defect ∧ novel heard shared ↔ shared ∧ ¬(heard ∨ defect) := by
  unfold faultless novel at *
  grind

theorem noveltyAlone (defect : Prop) (heard : Prop) (shared : Prop) : shared → (¬(faultless «rav-nachman-b-yaakov» defect ↔ novel heard shared) ↔ ¬(heard ↔ defect)) := by
  unfold faultless novel at *
  grind

end Talmud.NewGarmentReadings
