import VerifiedTalmud.Catalog

namespace Talmud.LayerClaim
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 9:1:10.
MODELING: Samuel bar Isaac’s concern about false attribution to layers. Assume a recognizable forbidden source defeats the cover story, without assuming the converse. -/

def screen (p : Person) (recognizable : Prop) (forbidden : Prop) (layerClaim : Prop) (credible : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ (recognizable → forbidden → layerClaim → ¬credible)

theorem concealmentCondition (recognizable : Prop) (forbidden : Prop) (layerClaim : Prop) (credible : Prop) : screen «rabbi-shmuel-b-yitzhak» recognizable forbidden layerClaim credible → forbidden → layerClaim → credible → ¬recognizable := by
  unfold screen at *
  grind

theorem noGuaranteedDeception  : screen «rabbi-shmuel-b-yitzhak» False True True True ∧ screen «rabbi-shmuel-b-yitzhak» False True True False := by
  unfold screen at *
  grind

end Talmud.LayerClaim
