import VerifiedTalmud.Catalog

namespace Talmud.PreparationAndAppointment
open Catalog

/- SOURCE: Pesachim 66a:1–2.
MODELING: Model Akiva's advance-preparation restriction alongside Eliezer's explicit appointed-time premise for the required rite. An appointed obligation here means the very task is fixed for this day. -/

def restriction (p : Person) (preparable : Prop) (overrides : Prop) := p=Person.akiva ∧ (preparable → ¬overrides)

def timeRule (p : Person) (appointed : Prop) (overrides : Prop) := p=Person.eliezer ∧ (appointed → overrides)

theorem conflictCondition (preparable : Prop) (appointed : Prop) (overrides : Prop) : restriction Person.akiva preparable overrides → timeRule Person.eliezer appointed overrides → appointed → ¬preparable := by
  unfold restriction timeRule at *
  grind

theorem unsettledResidualCase (preparable : Prop) (appointed : Prop) : ¬preparable → ¬appointed → restriction Person.akiva preparable True ∧ restriction Person.akiva preparable False ∧ timeRule Person.eliezer appointed False := by
  unfold restriction timeRule at *
  grind

end Talmud.PreparationAndAppointment
