import VerifiedTalmud.Catalog

namespace Talmud.BarrelAndBath
open Catalog

/- SOURCE: Niddah 2b:14–16.
MODELING: Use doubt versus definiteness for the two retrospective judgments. The suggested alignment is with Rabbi Shimon's doubtful bath ruling. Same standard means the two judgments must match. -/

def challenge (barrelDoubt : Prop) (bathDoubt : Prop) := barrelDoubt ∧ ¬bathDoubt

def alignment (p : Person) (barrelDoubt : Prop) (bathDoubt : Prop) (sameStandard : Prop) := p=«shimon-bar-yochai» ∧ bathDoubt ∧ (sameStandard → (barrelDoubt ↔ bathDoubt))

theorem necessarySwitch (barrelDoubt : Prop) (bathDoubt : Prop) : challenge barrelDoubt bathDoubt → ¬(barrelDoubt ↔ bathDoubt) := by
  unfold challenge at *
  grind

theorem solutionAndLimit (sameStandard : Prop) : alignment «shimon-bar-yochai» True True sameStandard ∧ (alignment «shimon-bar-yochai» False True sameStandard ↔ ¬sameStandard) := by
  unfold alignment at *
  grind

end Talmud.BarrelAndBath
