import VerifiedTalmud.Catalog

namespace Talmud.HandfulRefutation
open Catalog

/- SOURCE: Menachot 26b:3–4.
MODELING: Take the Rabbis’ stated disqualification rationale as the bridge challenged by Shimon’s position. The reverse implication is left open. -/

def ground (vesselRequired : Prop) (recoverable : Prop) := vesselRequired → ¬recoverable

def position (p : Person) (recoverable : Prop) := p=«shimon-bar-yochai» ∧ recoverable

theorem incompatibleReading (vesselRequired : Prop) (recoverable : Prop) : ground vesselRequired recoverable → position «shimon-bar-yochai» recoverable → ¬vesselRequired := by
  unfold ground position at *
  grind

theorem missingConverse (vesselRequired : Prop) (recoverable : Prop) : ¬vesselRequired → ground vesselRequired recoverable ∧ position «shimon-bar-yochai» True ∧ ¬position «shimon-bar-yochai» False := by
  unfold ground position at *
  grind

end Talmud.HandfulRefutation
