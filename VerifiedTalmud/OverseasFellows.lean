import VerifiedTalmud.Catalog

namespace Talmud.OverseasFellows
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 1:1:6.
MODELING: Contrast historical competence and retrospective validity as explanations of Joshua ben Levi’s leniency. Compare grounds, not final law. -/

def historical (p : Person) (fellows : Prop) := p=«rabbi-yehoshua-b-levi» ∧ fellows

def retrospective (p : Person) (completed : Prop) := p=«rabbi-yehoshua-b-levi» ∧ completed

theorem divergenceToday (fellows : Prop) (completed : Prop) : historical «rabbi-yehoshua-b-levi» fellows ∧ ¬retrospective «rabbi-yehoshua-b-levi» completed ↔ fellows ∧ ¬completed := by
  unfold historical retrospective at *
  grind

theorem converseCase (fellows : Prop) (completed : Prop) : retrospective «rabbi-yehoshua-b-levi» completed ∧ ¬historical «rabbi-yehoshua-b-levi» fellows ↔ completed ∧ ¬fellows := by
  unfold historical retrospective at *
  grind

end Talmud.OverseasFellows
