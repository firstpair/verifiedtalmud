import VerifiedTalmud.Catalog

namespace Talmud.TwoIntentionsAndBread
open Catalog

/- SOURCE: Menachot 47a:2–5.
MODELING: Track partial and full sanctity of the bread. Restrict to the three intention patterns explicitly discussed by requiring the later favorable intention to imply the earlier one. Any status includes partial status. -/

def rabbi (p : Person) (initial : Prop) (later : Prop) (anyStatus : Prop) (fullStatus : Prop) := p=rabi ∧ (anyStatus ↔ initial) ∧ (fullStatus ↔ initial ∧ later)

def strict (p : Person) (initial : Prop) (later : Prop) (anyStatus : Prop) (fullStatus : Prop) := p=«rabbi-elazar-b-shimon» ∧ (anyStatus ↔ initial ∧ later) ∧ (fullStatus ↔ initial ∧ later)

theorem preciseDisagreement (initial : Prop) (later : Prop) (anyStatus : Prop) (fullStatus : Prop) : (later → initial) → rabbi rabi initial later anyStatus fullStatus → (¬strict «rabbi-elazar-b-shimon» initial later anyStatus fullStatus ↔ initial ∧ ¬later) := by
  unfold rabbi strict at *
  grind

theorem fullStatusInvariant (initial : Prop) (later : Prop) (anyStatus : Prop) (fullStatus : Prop) : (later → initial) → (rabbi rabi initial later anyStatus fullStatus ∨ strict «rabbi-elazar-b-shimon» initial later anyStatus fullStatus) → (fullStatus ↔ later) ∧ (fullStatus → anyStatus) := by
  unfold rabbi strict at *
  grind

end Talmud.TwoIntentionsAndBread
