import VerifiedTalmud.Catalog

namespace Talmud.DifferingAppearances
open Catalog

/- SOURCE: Berakhot 17b:9–10.
MODELING: Contrast the two explanations avoiding reversal. The Rabbis’ model looks to public conformity. Shimon ben Gamliel’s model considers credible intent or an ordinary alternative explanation. -/

def rabbis (conforms : Prop) := conforms

def gamliel (p : Person) (credible : Prop) (ordinaryExcuse : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (credible ∨ ordinaryExcuse)

theorem recitationConcern (conforms : Prop) (credible : Prop) (ordinaryExcuse : Prop) : rabbis conforms ∧ ¬gamliel «rabban-shimon-b-gamliel-(ii)» credible ordinaryExcuse ↔ conforms ∧ ¬credible ∧ ¬ordinaryExcuse := by
  unfold rabbis gamliel at *
  grind

theorem idleObserver (conforms : Prop) (credible : Prop) (ordinaryExcuse : Prop) : ¬conforms → ¬credible → (gamliel «rabban-shimon-b-gamliel-(ii)» credible ordinaryExcuse ∧ ¬rabbis conforms ↔ ordinaryExcuse) := by
  unfold rabbis gamliel at *
  grind

end Talmud.DifferingAppearances
