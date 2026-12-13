import VerifiedTalmud.Catalog

namespace Talmud.TemporalParity
open Catalog

/- SOURCE: Zevachim 46a:4–6.
MODELING: Yohanan reads parity of misuse status before and after atonement. Test the proposed post-completion premise separately, before the objection from ashes. -/

def temporalParity (p : Person) (prior : Prop) (later : Prop) (completedRule : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((prior ↔ later) ∧ (completedRule → ¬later))

theorem criterion (prior : Prop) (later : Prop) : temporalParity «rabbi-yochanan-b-napacha» prior later True ↔ ¬prior ∧ ¬later := by
  unfold temporalParity at *
  grind

theorem consequence (later : Prop) (completedRule : Prop) : temporalParity «rabbi-yochanan-b-napacha» True later completedRule ↔ later ∧ ¬completedRule := by
  unfold temporalParity at *
  grind

end Talmud.TemporalParity
