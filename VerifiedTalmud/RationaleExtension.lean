import VerifiedTalmud.Catalog

namespace Talmud.RationaleExtension
open Catalog

/- SOURCE: Yevamot 23a:13–14.
MODELING: Compare the proposed narrow seven-nation reading with extension by Shimon’s rationale, using the latter as an additional ground only. -/

def wide (p : Person) (seven : Prop) (rationale : Prop) (excluded : Prop) := p=«shimon-bar-yochai» ∧ (excluded ↔ seven ∨ rationale)

def limited (seven : Prop) (excluded : Prop) := excluded ↔ seven

theorem exactExtension (seven : Prop) (rationale : Prop) (excluded : Prop) : wide «shimon-bar-yochai» seven rationale excluded → (¬limited seven excluded ↔ ¬seven ∧ rationale) := by
  unfold wide limited at *
  grind

theorem sharedEvidence (seven : Prop) (rationale : Prop) (excluded : Prop) : seven → (wide «shimon-bar-yochai» seven rationale excluded ↔ limited seven excluded) ∧ (wide «shimon-bar-yochai» seven rationale excluded ↔ excluded) := by
  unfold wide limited at *
  grind

end Talmud.RationaleExtension
