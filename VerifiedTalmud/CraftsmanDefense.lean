import VerifiedTalmud.Catalog

namespace Talmud.CraftsmanDefense
open Catalog

/- SOURCE: Bava Batra 45a:7–9.
MODELING: Abaye tests Rabba’s alternative-plea argument. Assume a witnessed deposit bars denial and leave the availability of a return plea conditional. Distinguish suggested defenses from actual return. -/

def alternative (p : Person) (witnessed : Prop) (returnPlea : Prop) := p=abaye ∧ (¬witnessed ∨ returnPlea)

theorem criterion (witnessed : Prop) (returnPlea : Prop) : alternative abaye witnessed returnPlea ∧ witnessed ↔ witnessed ∧ returnPlea := by
  unfold alternative at *
  grind

theorem consequence (witnessed : Prop) (returnPlea : Prop) : alternative abaye False returnPlea ∧ ¬alternative abaye witnessed returnPlea ↔ witnessed ∧ ¬returnPlea := by
  unfold alternative at *
  grind

end Talmud.CraftsmanDefense
