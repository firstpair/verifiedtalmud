import VerifiedTalmud.Catalog

namespace Talmud.BalaamStages
open Catalog

/- SOURCE: Sanhedrin 106a:17.
MODELING: Model Johanan’s resolution by a transition between two stages in Balaam’s career. No absolute date assigned. -/

def stages (p : Person) (earlier : Nat) (later : Nat) (change : Nat) := p=«balaam» ∧ earlier<change ∧ change≤later

theorem earlierReport (earlier : Nat) (later : Nat) (change : Nat) : stages «balaam» earlier later change → earlier<later := by
  unfold stages at *
  grind

theorem datingAmbiguity (earlier : Nat) (later : Nat) : stages «balaam» earlier later (earlier+1) ∧ stages «balaam» earlier later later ∧ earlier+1≠later ↔ earlier+2≤later := by
  unfold stages at *
  grind

end Talmud.BalaamStages
