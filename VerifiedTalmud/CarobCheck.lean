import VerifiedTalmud.Catalog

namespace Talmud.CarobCheck
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 3:6:4–5.
MODELING: Distinguish the private verification permission of Rabban Simeon from the butcher’s hand estimate. Test unqualified application to overlapping roles. -/

def privateCheck (p : Person) (verify : Prop) (allowed : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (verify → allowed)

def dealer (handEstimate : Prop) (allowed : Prop) := handEstimate → ¬allowed

theorem conflictingUses (verify : Prop) (handEstimate : Prop) (allowed : Prop) : privateCheck «rabban-shimon-b-gamliel-(ii)» verify allowed → dealer handEstimate allowed → ¬(verify ∧ handEstimate) := by
  unfold privateCheck dealer at *
  grind

theorem exclusiveRoles (verify : Prop) (handEstimate : Prop) (allowed : Prop) : ¬(verify ↔ handEstimate) → (privateCheck «rabban-shimon-b-gamliel-(ii)» verify allowed ∧ dealer handEstimate allowed ↔ (allowed ↔ verify)) := by
  unfold privateCheck dealer at *
  grind

end Talmud.CarobCheck
