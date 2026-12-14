import VerifiedTalmud.Catalog

namespace Talmud.RahabReport
open Catalog

/- SOURCE: Sotah 34a:4.
MODELING: Use the order of the two quotations in Rahab’s report. Assume the news followed the event, the reaction was immediate, and both predated the report. Do not estimate historical dates. -/

def story (p : Person) (event : Nat) (hearing : Nat) (response : Nat) (account : Nat) := p=«rahab» ∧ event<hearing ∧ hearing=response ∧ response<account

theorem minimumInterval (event : Nat) (hearing : Nat) (response : Nat) (account : Nat) : story «rahab» event hearing response account → event+2≤account := by
  unfold story at *
  grind

theorem admissibleDelays (event : Nat) (hearing : Nat) (response : Nat) (account : Nat) : story «rahab» event hearing response account → 0<response-event ∧ response-event<account-event := by
  unfold story at *
  grind

end Talmud.RahabReport
