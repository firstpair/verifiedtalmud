import VerifiedTalmud.Catalog

namespace Talmud.AvoidedObstacle
open Catalog

/- SOURCE: Yoma 67b:1–5.
MODELING: Rava favors permission because the command would not introduce a stumbling block. Make the link from prohibition to foreseeable difficulty a separate premise. -/

def avoidedObstacle (p : Person) (forbidden : Prop) (exposure : Prop) (obstacle : Prop) := p=rava ∧ ((forbidden → exposure → obstacle) ∧ ¬obstacle)

theorem criterion (forbidden : Prop) (obstacle : Prop) : avoidedObstacle rava forbidden True obstacle ↔ ¬forbidden ∧ ¬obstacle := by
  unfold avoidedObstacle at *
  grind

theorem consequence (exposure : Prop) (obstacle : Prop) : avoidedObstacle rava True exposure obstacle ↔ ¬exposure ∧ ¬obstacle := by
  unfold avoidedObstacle at *
  grind

end Talmud.AvoidedObstacle
