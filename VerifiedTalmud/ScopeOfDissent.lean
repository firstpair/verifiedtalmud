import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfDissent
open Catalog

/- SOURCE: Chullin 86a:12–14.
MODELING: Compare a last-clause-only disagreement with the conclusion that the Rabbis waited for Rabbi Meir to finish and rejected both parts. Delay concerns placement of their response. -/

def narrow (firstDispute : Prop) (lastDispute : Prop) (delayed : Prop) := delayed ∧ ¬firstDispute ∧ lastDispute

def broad (firstDispute : Prop) (lastDispute : Prop) (delayed : Prop) := delayed ∧ firstDispute ∧ lastDispute

theorem positionAloneInsufficient (lastDispute : Prop) (delayed : Prop) : delayed → lastDispute → narrow False lastDispute delayed ∧ broad True lastDispute delayed := by
  unfold narrow broad at *
  grind

theorem neededEvidence (firstDispute : Prop) (lastDispute : Prop) (delayed : Prop) : (narrow firstDispute lastDispute delayed ∨ broad firstDispute lastDispute delayed) → (narrow firstDispute lastDispute delayed ↔ ¬firstDispute) ∧ (broad firstDispute lastDispute delayed ↔ firstDispute) := by
  unfold narrow broad at *
  grind

end Talmud.ScopeOfDissent
