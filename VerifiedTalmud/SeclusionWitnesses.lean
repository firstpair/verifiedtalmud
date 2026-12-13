import VerifiedTalmud.Catalog

namespace Talmud.SeclusionWitnesses
open Catalog

/- SOURCE: Gittin 81b:4–6.
MODELING: Compare the dispute location in Rabbi Shimon ben Elazar's account with the reconstruction using only witnesses of seclusion. Track the location of a dispute, not a resulting personal status. -/

def report (p : Person) (observed : Prop) := p=«rabbi-shimon-b-elazar» ∧ observed

def reconstruction (observed : Prop) (secluded : Prop) := secluded ∧ ¬observed

theorem noCommonExample (observed : Prop) (secluded : Prop) : report «rabbi-shimon-b-elazar» observed → ¬reconstruction observed secluded := by
  unfold report reconstruction at *
  grind

theorem jointCoverage (observed : Prop) (secluded : Prop) : ¬report «rabbi-shimon-b-elazar» observed ∧ ¬reconstruction observed secluded ↔ ¬observed ∧ ¬secluded := by
  unfold report reconstruction at *
  grind

end Talmud.SeclusionWitnesses
