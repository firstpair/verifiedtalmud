import VerifiedTalmud.Catalog

namespace Talmud.ConditionalOfferingReading
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 8:2:4.
MODELING: Simeon's stipulation selects one designation for each state. Exclude the disputed reading of the Sages' response. The English supplies a negation absent from the printed Hebrew. -/

def stipulation (p : Person) (impure : Prop) (duty : Prop) (doubt : Prop) := p=«shimon-bar-yochai» ∧ (duty ↔ impure) ∧ (doubt ↔ ¬impure)

theorem exclusiveRoles (impure : Prop) (duty : Prop) (doubt : Prop) : stipulation «shimon-bar-yochai» impure duty doubt → (duty ∨ doubt) ∧ ¬(duty ∧ doubt) := by
  unfold stipulation at *
  grind

theorem distinctStates (impure : Prop) (duty doubt other otherDuty : Prop) : stipulation «shimon-bar-yochai» impure duty doubt → stipulation «shimon-bar-yochai» other otherDuty doubt → (impure ↔ other) ∧ (duty ↔ otherDuty) := by
  unfold stipulation at *
  grind

end Talmud.ConditionalOfferingReading
