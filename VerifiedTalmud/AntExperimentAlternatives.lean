import VerifiedTalmud.Catalog

namespace Talmud.AntExperimentAlternatives
open Catalog

/- SOURCE: Chullin 57b:10–12.
MODELING: Represent Rav Aha son of Rava's three alternatives after the reported immediate action. Polity denotes a system of kingship, even during an interregnum. This tracks the inference only. -/

def compatible (p : Person) (polity : Prop) (present : Prop) (decree : Prop) (interval : Prop) := p=«rav-aha-b-rava» ∧ (polity → present ∨ decree ∨ interval)

theorem exclusionRequirement (present : Prop) (decree : Prop) (interval : Prop) : ¬compatible «rav-aha-b-rava» True present decree interval ↔ ¬present ∧ ¬decree ∧ ¬interval := by
  unfold compatible at *
  grind

theorem visibleAbsenceInsufficient (polity : Prop) (present : Prop) (decree : Prop) (interval : Prop) : ¬present → ¬decree → (compatible «rav-aha-b-rava» polity present decree interval ↔ ¬polity ∨ interval) := by
  unfold compatible at *
  grind

end Talmud.AntExperimentAlternatives
