import VerifiedTalmud.Catalog

namespace Talmud.OriginLimit
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 7:2:3.
MODELING: Test generalizing Simeon’s origin-size explanation to the sub-olive example in Yudan’s question. Assume the proposed threshold normally equals an olive. -/

def transfer (p : Person) (initial : Nat) (threshold : Nat) := p=«shimon-bar-yochai» ∧ initial=threshold

def objection (initial : Nat) (olive : Nat) := initial<olive

theorem incompatibility (initial : Nat) (threshold : Nat) (olive : Nat) : transfer «shimon-bar-yochai» initial threshold → objection initial olive → threshold<olive := by
  unfold transfer objection at *
  grind

theorem neededException (initial : Nat) (threshold : Nat) (olive : Nat) : threshold=olive → objection initial olive → ¬transfer «shimon-bar-yochai» initial threshold := by
  unfold transfer objection at *
  grind

end Talmud.OriginLimit
