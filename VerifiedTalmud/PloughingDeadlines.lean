import VerifiedTalmud.Catalog

namespace Talmud.PloughingDeadlines
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 2:1:1.
MODELING: Use Simeon's fixed dates to compare a plain field and an orchard, abstracting from local planting practices. Endpoints are modeled as exclusive in both cases. -/

def permitted (p : Person) (day : Nat) (pesach : Nat) (weeks : Nat) (orchard : Prop) := p=«shimon-bar-yochai» ∧ ((orchard ∧ day<weeks) ∨ (¬orchard ∧ day<pesach))

theorem seasonalDifference (day : Nat) (pesach : Nat) (weeks : Nat) : permitted «shimon-bar-yochai» day pesach weeks True ∧ ¬permitted «shimon-bar-yochai» day pesach weeks False ↔ pesach≤day ∧ day<weeks := by
  unfold permitted at *
  grind

theorem uniformLocalDeadline (pesach : Nat) (weeks : Nat) (answer : Prop) : pesach<weeks → ¬((answer ↔ permitted «shimon-bar-yochai» pesach pesach weeks True) ∧ (answer ↔ permitted «shimon-bar-yochai» pesach pesach weeks False)) := by
  unfold permitted at *
  grind

end Talmud.PloughingDeadlines
