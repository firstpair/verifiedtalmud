import VerifiedTalmud.Catalog

namespace Talmud.FlavorChallenge
open Catalog

/- SOURCE: Nazir 37a:3–5.
MODELING: Abaye proposes that the verse governs flavor rather than quantitative combination. Compare whether the two proposed routes can distinguish a mixture, without adjudicating the exegesis. -/

def flavorChallenge (p : Person) (taste : Prop) (forbidden : Nat) (permitted : Nat) (required : Nat) := p=abaye ∧ (taste ∧ forbidden+permitted<required)

theorem criterion (taste : Prop) (forbidden : Nat) (permitted : Nat) (required : Nat) (h : flavorChallenge abaye taste forbidden permitted required) : forbidden<required ∧ permitted<required := by
  unfold flavorChallenge at *
  grind

theorem consequence (taste : Prop) (forbidden : Nat) (permitted : Nat) (required : Nat) : flavorChallenge abaye taste forbidden permitted required ∧ ¬flavorChallenge abaye taste forbidden (permitted+1) required ↔ taste ∧ forbidden+permitted+1=required := by
  unfold flavorChallenge at *
  grind

end Talmud.FlavorChallenge
