import VerifiedTalmud.Catalog

namespace Talmud.TimedOverrides
open Catalog

/- SOURCE: Temurah 14a:3–4.
MODELING: Compare the unqualified communal distinction with Rabbi Meir's time criterion for the two overrides. Use fixed time as a classifier on the cases considered. The griddle cakes and Yom Kippur bull supply individual, fixed-time examples. -/

def ownership (communal : Prop) (overrideDay : Prop) (overrideImpurity : Prop) := (overrideDay ↔ communal) ∧ (overrideImpurity ↔ communal)

def schedule (p : Person) (fixedTime : Prop) (overrideDay : Prop) (overrideImpurity : Prop) := p=«rabbi-meir» ∧ (overrideDay ↔ fixedTime) ∧ (overrideImpurity ↔ fixedTime)

theorem reconcilingCriteria (communal : Prop) (fixedTime : Prop) (overrideDay : Prop) (overrideImpurity : Prop) : schedule «rabbi-meir» fixedTime overrideDay overrideImpurity → (ownership communal overrideDay overrideImpurity ↔ (communal ↔ fixedTime)) := by
  unfold ownership schedule at *
  grind

theorem doubleCounterexample (communal : Prop) (fixedTime : Prop) (overrideDay : Prop) (overrideImpurity : Prop) : schedule «rabbi-meir» fixedTime overrideDay overrideImpurity → ¬communal → fixedTime → overrideDay ∧ overrideImpurity ∧ ¬ownership communal overrideDay overrideImpurity := by
  unfold ownership schedule at *
  grind

end Talmud.TimedOverrides
