import VerifiedTalmud.Catalog

namespace Talmud.PriorConsultation
open Catalog

/- SOURCE: Temurah 23a:6.
MODELING: Rav's account distinguishes unilateral completion from prior consultation. Compare advice and pasture outcomes in the two branches, with choice tracked only upon consultation. -/

def rabbi (p : Person) (consulted : Prop) (chooseLost : Prop) (pasture : Prop) := p=rabi ∧ ¬pasture ∧ (consulted → ¬chooseLost)

def sages (consulted : Prop) (chooseLost : Prop) (pasture : Prop) := (pasture ↔ consulted) ∧ (consulted → chooseLost)

theorem sharedDisposition (consulted : Prop) (chooseLost : Prop) (pasture : Prop) : rabbi rabi consulted chooseLost pasture ∧ sages consulted chooseLost pasture ↔ ¬consulted ∧ ¬pasture := by
  unfold rabbi sages at *
  grind

theorem inferringAdvice (consulted : Prop) (chooseLost : Prop) (pasture : Prop) : rabbi rabi consulted chooseLost pasture ∨ sages consulted chooseLost pasture → pasture → consulted ∧ chooseLost ∧ ¬rabbi rabi consulted chooseLost pasture := by
  unfold rabbi sages at *
  grind

end Talmud.PriorConsultation
