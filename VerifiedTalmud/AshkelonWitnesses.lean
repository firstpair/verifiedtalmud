import VerifiedTalmud.Catalog

namespace Talmud.AshkelonWitnesses
open Catalog

/- SOURCE: Ketubot 27a:2.
MODELING: Rava’s proof from the reported testimony. Test consistency of accepting captivity evidence while rejecting the witnesses’ two assurances. -/

def acceptance (p : Person) (collateral : Prop) (noSeclusion : Prop) (noViolation : Prop) := p=rava ∧ (collateral → noSeclusion ∧ noViolation)

def reverse (collateral : Prop) (noSeclusion : Prop) (noViolation : Prop) := ¬(noSeclusion ∧ noViolation) → ¬collateral

theorem equivalentAdmonitions (collateral : Prop) (noSeclusion : Prop) (noViolation : Prop) : acceptance rava collateral noSeclusion noViolation ↔ reverse collateral noSeclusion noViolation := by
  unfold acceptance reverse at *
  grind

theorem selectiveRejection (collateral : Prop) (noSeclusion : Prop) (noViolation : Prop) : ¬acceptance rava collateral noSeclusion noViolation ↔ collateral ∧ (¬noSeclusion ∨ ¬noViolation) := by
  unfold acceptance at *
  grind

end Talmud.AshkelonWitnesses
