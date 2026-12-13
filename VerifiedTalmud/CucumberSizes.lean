import VerifiedTalmud.Catalog

namespace Talmud.CucumberSizes
open Catalog

/- SOURCE: Berakhot 57b:17–18.
MODELING: Rav’s table report and the size distinction. Treat serving as compatible with avoiding harmful items for this proposed reconciliation. -/

def report (p : Person) (served : Prop) := p=rav ∧ served

def caution (served : Prop) (large : Prop) (harmful : Prop) := (large → harmful) ∧ (served → ¬harmful)

theorem forcedSize (served : Prop) (large : Prop) (harmful : Prop) : report rav served → caution served large harmful → ¬large := by
  unfold report caution at *
  grind

theorem needCaution (served : Prop) (large : Prop) (harmful : Prop) : report rav served → (large → harmful) → large → harmful ∧ ¬caution served large harmful := by
  unfold report caution at *
  grind

end Talmud.CucumberSizes
