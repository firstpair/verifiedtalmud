import VerifiedTalmud.Catalog

namespace Talmud.AssessmentAlternative
open Catalog

/- SOURCE: Bekhorot 15a:1–4.
MODELING: In the proposed explanation through Reish Lakish, distinguish absence of assessment from a separate bar to redemption. Test why burial alone may not identify the first ground. -/

def assessmentAlternative (p : Person) (assessment : Prop) (other : Prop) (burial : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((burial ↔ assessment ∨ other))

theorem criterion (assessment : Prop) (other : Prop) (burial : Prop) (h : assessmentAlternative «rabbi-shimon-b-lakish» assessment other burial) (b : burial) (n : ¬other) : assessment := by
  unfold assessmentAlternative at *
  grind

theorem consequence (other : Prop) : assessmentAlternative «rabbi-shimon-b-lakish» True other True ∧ assessmentAlternative «rabbi-shimon-b-lakish» False other True ↔ other := by
  unfold assessmentAlternative at *
  grind

end Talmud.AssessmentAlternative
