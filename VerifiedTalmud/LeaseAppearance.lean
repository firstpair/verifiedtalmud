import VerifiedTalmud.Catalog

namespace Talmud.LeaseAppearance
open Catalog

/- SOURCE: Avodah Zarah 21b:2–4.
MODELING: The inference from Rabban Shimon ben Gamliel’s bathhouse case depends on attribution to the owner and the absence of a customary independent operation explanation. -/

def leaseAppearance (p : Person) (owner : Prop) (work : Prop) (independent : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (owner ∧ work ∧ ¬independent)

theorem criterion (owner : Prop) (work : Prop) : leaseAppearance «rabban-shimon-b-gamliel-(ii)» owner work False ∧ ¬leaseAppearance «rabban-shimon-b-gamliel-(ii)» owner work True ↔ owner ∧ work := by
  unfold leaseAppearance at *
  grind

theorem consequence (owner : Prop) (work : Prop) (independent : Prop) (other : Prop) : leaseAppearance «rabban-shimon-b-gamliel-(ii)» owner (work ∨ other) independent ↔ leaseAppearance «rabban-shimon-b-gamliel-(ii)» owner work independent ∨ leaseAppearance «rabban-shimon-b-gamliel-(ii)» owner other independent := by
  unfold leaseAppearance at *
  grind

end Talmud.LeaseAppearance
