import VerifiedTalmud.Catalog

namespace Talmud.EmbeddedChair
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:3:4.
MODELING: Distinguish the reported agreement about moving the chair from extending permission to return it. Analogy marks adoption of the proposed bridge. -/

def agreement (p : Person) (move : Prop) := p=«shimon-bar-yochai» ∧ move

def extension (move : Prop) (restore : Prop) (analogy : Prop) := analogy → (move → restore)

theorem requiredBridge (move : Prop) (restore : Prop) (analogy : Prop) : agreement «shimon-bar-yochai» move → ¬restore → (¬extension move restore analogy ↔ analogy) := by
  unfold agreement extension at *
  grind

theorem independentIssue (move : Prop) : agreement «shimon-bar-yochai» move → extension move False False ∧ extension move True False := by
  unfold agreement extension at *
  grind

end Talmud.EmbeddedChair
