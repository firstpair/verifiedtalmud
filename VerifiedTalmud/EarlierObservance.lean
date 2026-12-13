import VerifiedTalmud.Catalog

namespace Talmud.EarlierObservance
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:1:15.
MODELING: Compare Gamliel’s son’s conditional on practiced commandments with the later restriction to the earlier period. No assertion about present communities. -/

def broad (p : Person) (practiced : Prop) (exact : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (practiced → exact)

def limited (practiced : Prop) (exact : Prop) (earlier : Prop) := earlier → practiced → exact

theorem temporalException (practiced : Prop) (exact : Prop) (earlier : Prop) : limited practiced exact earlier ∧ ¬broad «rabban-shimon-b-gamliel-(ii)» practiced exact ↔ ¬earlier ∧ practiced ∧ ¬exact := by
  unfold broad limited at *
  grind

theorem emptyDomain (practiced : Prop) (earlier : Prop) : ¬practiced → broad «rabban-shimon-b-gamliel-(ii)» practiced False ∧ limited practiced False earlier := by
  unfold broad limited at *
  grind

end Talmud.EarlierObservance
