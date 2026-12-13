import VerifiedTalmud.Catalog

namespace Talmud.OvernightService
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 2:1:12.
MODELING: Night to day only. Compare Rabbi’s need to renew with Elazar ben Shimon’s continuity during service. Do not decide the parenthesized day-to-night variant. -/

def duty (p : Person) (newDay : Prop) (renewed : Prop) := p=rabi ∧ (newDay → renewed)

def exception (p : Person) (newDay : Prop) (working : Prop) (renewed : Prop) := p=«rabbi-elazar-b-shimon» ∧ (newDay ∧ ¬working → renewed)

theorem practicalContrast (newDay : Prop) (working : Prop) (renewed : Prop) : exception «rabbi-elazar-b-shimon» newDay working renewed ∧ ¬duty rabi newDay renewed ↔ newDay ∧ working ∧ ¬renewed := by
  unfold duty exception at *
  grind

theorem continuingRestriction (newDay : Prop) (working : Prop) (renewed : Prop) : duty rabi newDay renewed → exception «rabbi-elazar-b-shimon» newDay working renewed := by
  unfold duty exception at *
  grind

end Talmud.OvernightService
