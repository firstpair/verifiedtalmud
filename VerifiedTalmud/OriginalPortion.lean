import VerifiedTalmud.Catalog

namespace Talmud.OriginalPortion
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 1:5:4–5.
MODELING: Encode the alternatives in the cited Yose ruling, holding the relevant processing conditions fixed. Replaced means a second separation. The first remaining available permits redesignation. -/

def repair (p : Person) (remains : Prop) (named : Prop) (replaced : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((remains ∧ named) ∨ (¬remains ∧ replaced))

theorem requiringASecondAct (remains : Prop) (named : Prop) (replaced : Prop) : ¬named → (repair «rabbi-yose-b-chalafta» remains named replaced ↔ ¬remains ∧ replaced) := by
  unfold repair at *
  grind

theorem uncertainSurvival (named : Prop) (replaced : Prop) : repair «rabbi-yose-b-chalafta» True named replaced ∧ repair «rabbi-yose-b-chalafta» False named replaced ↔ named ∧ replaced := by
  unfold repair at *
  grind

end Talmud.OriginalPortion
