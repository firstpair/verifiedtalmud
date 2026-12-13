import VerifiedTalmud.Catalog

namespace Talmud.DocumentInvestigation
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:3:1–2.
MODELING: Reconcile the signature exceptions with Lakish’s analogy to completed judicial investigation by modeling outside verification as the point of independent authentication. Restrict to the specified claims. -/

def authentication (others : Prop) (comparison : Prop) (investigated : Prop) := investigated ↔ others ∨ comparison

def court (p : Person) (investigated : Prop) (retract : Prop) := p=«rabbi-shimon-b-lakish» ∧ (retract ↔ ¬investigated)

theorem independentRoutes (others : Prop) (comparison : Prop) (investigated : Prop) (retract : Prop) : authentication others comparison investigated → court «rabbi-shimon-b-lakish» investigated retract → (retract ↔ ¬others ∧ ¬comparison) := by
  unfold authentication court at *
  grind

theorem whichEvidenceWasDecisive (others : Prop) (comparison : Prop) (investigated : Prop) (retract : Prop) : authentication others comparison investigated → court «rabbi-shimon-b-lakish» investigated retract → ¬comparison → ¬retract → others ∧ court «rabbi-shimon-b-lakish» False True := by
  unfold authentication court at *
  grind

end Talmud.DocumentInvestigation
