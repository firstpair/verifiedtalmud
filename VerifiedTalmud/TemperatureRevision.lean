import VerifiedTalmud.Catalog

namespace Talmud.TemperatureRevision
open Catalog

/- SOURCE: Pesachim 76a:8–9.
MODELING: Model rinsing alone under Samuel's initial formulation and the correction that interposes peeling. No food-safety conclusion. -/

def initial (p : Person) (bottomHot : Prop) := p=«shmuel-(amora)» ∧ ¬bottomHot

def revised (topHot : Prop) (bottomHot : Prop) := ¬bottomHot ∧ ¬topHot

theorem onlyRevisedCase (topHot : Prop) (bottomHot : Prop) : initial «shmuel-(amora)» bottomHot ∧ ¬revised topHot bottomHot ↔ topHot ∧ ¬bottomHot := by
  unfold initial revised at *
  grind

theorem orderSensitivity (topHot : Prop) (bottomHot : Prop) : (revised topHot bottomHot ↔ revised bottomHot topHot) ∧ (¬(topHot ↔ bottomHot) → ¬(initial «shmuel-(amora)» bottomHot ↔ initial «shmuel-(amora)» topHot)) := by
  unfold initial revised at *
  grind

end Talmud.TemperatureRevision
