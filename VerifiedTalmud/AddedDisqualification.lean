import VerifiedTalmud.Catalog

namespace Talmud.AddedDisqualification
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:7:1–2.
MODELING: Track only the level of authority in Akiva's addition. A disqualification instead of impurity counts as a further concession at the same level. No comparison across levels is inferred. -/

def reading (p : Person) (priorBiblical : Prop) (addedBiblical : Prop) := p=«rabbi-yochanan-b-napacha» ∧ priorBiblical ∧ addedBiblical

def alternative (p : Person) (priorBiblical : Prop) := p=«bar-kappara» ∧ ¬priorBiblical

def parallel (priorBiblical : Prop) (addedBiblical : Prop) := priorBiblical ↔ addedBiblical

theorem reasonForTheQualification (priorBiblical : Prop) (addedBiblical : Prop) : alternative «bar-kappara» priorBiblical → (parallel priorBiblical addedBiblical ↔ ¬addedBiblical) := by
  unfold alternative parallel at *
  grind

theorem exhaustion (priorBiblical : Prop) (addedBiblical : Prop) : parallel priorBiblical addedBiblical ↔ reading «rabbi-yochanan-b-napacha» priorBiblical addedBiblical ∨ alternative «bar-kappara» priorBiblical ∧ ¬addedBiblical := by
  unfold reading alternative parallel at *
  grind

end Talmud.AddedDisqualification
