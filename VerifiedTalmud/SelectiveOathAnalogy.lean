import VerifiedTalmud.Catalog

namespace Talmud.SelectiveOathAnalogy
open Catalog

/- SOURCE: Shevuot 34b:22–24.
MODELING: The Gemara considers distinguishing the intentional versus inadvertent comparison from the externally imposed versus self-imposed oath comparison. Blanket denotes rejection of both inferences. -/

def allRejected (intention : Prop) (external : Prop) (blanket : Prop) := blanket ↔ ¬intention ∧ ¬external

def selective (p : Person) (intention : Prop) (external : Prop) := p=«shimon-bar-yochai» ∧ ¬intention ∧ external

theorem noGlobalRejection (intention : Prop) (external : Prop) (blanket : Prop) : allRejected intention external blanket → selective «shimon-bar-yochai» intention external → ¬blanket := by
  unfold allRejected selective at *
  grind

theorem whatRemainsUndecided (intention : Prop) : ¬intention → allRejected intention False True ∧ allRejected intention True False := by
  unfold allRejected at *
  grind

end Talmud.SelectiveOathAnalogy
