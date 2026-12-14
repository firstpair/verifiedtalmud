import VerifiedTalmud.Catalog

namespace Talmud.RivalBloodCategories
open Catalog

/- SOURCE: Keritot 22a:11–13.
MODELING: Compare the strict flow criterion with Shimon's temporal classification beginning from the stated boundary. Late includes the boundary. Ritual classification only. -/

def flowRule (flowing : Prop) (classified : Prop) := classified ↔ flowing

def timeRule (p : Person) (late : Prop) (classified : Prop) := p=«shimon-bar-yochai» ∧ (classified ↔ late)

theorem divergentTests (flowing : Prop) (late : Prop) (classified : Prop) : ¬(flowRule flowing classified ↔ timeRule «shimon-bar-yochai» late classified) ↔ ¬(flowing ↔ late) := by
  unfold flowRule timeRule at *
  grind

theorem edgeCase (flowing : Prop) (late : Prop) (classified : Prop) : ¬flowing → late → (timeRule «shimon-bar-yochai» late classified ∧ ¬flowRule flowing classified ↔ classified) := by
  unfold flowRule timeRule at *
  grind

end Talmud.RivalBloodCategories
