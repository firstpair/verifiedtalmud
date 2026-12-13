import VerifiedTalmud.Catalog

namespace Talmud.ProtestTiming
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 1:2:3.
MODELING: Compare the initially conceded late protest with Zeira's explanation applied to both orders when remarriage occurred. Equal time is outside the two cases. -/

def earlyRule (objection : Nat) (wedding : Nat) (remarried : Prop) (invalid : Prop) := remarried ∧ wedding<objection → invalid

def extended (p : Person) (objection : Nat) (wedding : Nat) (remarried : Prop) (invalid : Prop) := p=«rav-zera» ∧ (remarried ∧ objection≠wedding → invalid)

theorem addedRuling (objection : Nat) (wedding : Nat) (remarried : Prop) (invalid : Prop) : earlyRule objection wedding remarried invalid ∧ ¬extended «rav-zera» objection wedding remarried invalid ↔ objection<wedding ∧ remarried ∧ ¬invalid := by
  unfold earlyRule extended at *
  grind

theorem temporalInvariance (objection : Nat) (wedding : Nat) (remarried : Prop) (invalid : Prop) : remarried → objection≠wedding → (extended «rav-zera» objection wedding remarried invalid ↔ invalid) ∧ (extended «rav-zera» wedding objection remarried invalid ↔ invalid) := by
  unfold extended at *
  grind

end Talmud.ProtestTiming
