import VerifiedTalmud.Catalog

namespace Talmud.AgencyDeviation
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 3:2:5.
MODELING: Model Lakish’s objection to purely verbal withdrawal. Restrict potential failure to revocation and the proposed directional mismatch. -/

def bar (p : Person) (words : Prop) (revoked : Prop) := p=«rabbi-shimon-b-lakish» ∧ (words → ¬revoked)

def causes (revoked : Prop) (deviation : Prop) (invalid : Prop) := invalid ↔ revoked ∨ deviation

theorem alternativeExplanation (words : Prop) (revoked : Prop) (deviation : Prop) (invalid : Prop) : bar «rabbi-shimon-b-lakish» words revoked → words → causes revoked deviation invalid → (invalid ↔ deviation) := by
  unfold bar causes at *
  grind

theorem counterexampleLimit (words : Prop) (revoked : Prop) (deviation : Prop) (invalid : Prop) : bar «rabbi-shimon-b-lakish» words revoked → causes revoked deviation invalid → invalid → ¬deviation → ¬words := by
  unfold bar causes at *
  grind

end Talmud.AgencyDeviation
