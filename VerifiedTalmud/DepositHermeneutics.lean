import VerifiedTalmud.Catalog

namespace Talmud.DepositHermeneutics
open Catalog

/- SOURCE: Shevuot 37b:12–16.
MODELING: Use legal movability including assimilation to land. A document lacks intrinsic monetary value. -/

def broad (p : Person) (document : Prop) := p=Person.eliezer ∧ ¬document

def likeDetail (movable : Prop) (intrinsic : Prop) := movable ∧ intrinsic

theorem inclusion (document : Prop) (movable : Prop) (intrinsic : Prop) : (document → ¬intrinsic) → likeDetail movable intrinsic → broad Person.eliezer document := by
  unfold broad likeDetail at *
  grind

theorem exactResidualClass (document : Prop) (movable : Prop) (intrinsic : Prop) : broad Person.eliezer document ∧ ¬likeDetail movable intrinsic ↔ ¬document ∧ (¬movable ∨ ¬intrinsic) := by
  unfold broad likeDetail at *
  grind

end Talmud.DepositHermeneutics
