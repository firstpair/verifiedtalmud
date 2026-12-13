import VerifiedTalmud.Catalog

namespace Talmud.PriorDisqualificationInterpretation
open Catalog

/- SOURCE: Kiddushin 57a:9.
MODELING: Analyze Lakish's response to Yohanan's benefit objection. Treat the prior hidden defect as precluding sanctity and acquired sanctity as precluding benefit on the questioned reading. -/

def answer (p : Person) (hidden : Prop) (sanctified : Prop) := p=«rabbi-shimon-b-lakish» ∧ (hidden → ¬sanctified)

def restriction (sanctified : Prop) (permitted : Prop) := sanctified → ¬permitted

theorem whereTheObjectionFails (hidden : Prop) (sanctified : Prop) : answer «rabbi-shimon-b-lakish» hidden sanctified → hidden → restriction sanctified True ∧ restriction sanctified False := by
  unfold answer restriction at *
  grind

theorem converseIsUnsupported (sanctified : Prop) (permitted : Prop) : restriction sanctified permitted → permitted → ¬sanctified ∧ answer «rabbi-shimon-b-lakish» False sanctified ∧ answer «rabbi-shimon-b-lakish» True sanctified := by
  unfold answer restriction at *
  grind

end Talmud.PriorDisqualificationInterpretation
