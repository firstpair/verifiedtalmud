import VerifiedTalmud.Catalog

namespace Talmud.TwoSchoolsCommonLimit
open Catalog

/- SOURCE: Kiddushin 75b:6.
MODELING: Use Elazar's statement of agreement as two necessary prerequisites to the disputed status. Do not infer sufficiency or settle the disagreements on individual cases. -/

def shared (p : Person) (status : Prop) (relation : Prop) (penalty : Prop) := p=«rabbi-elazar-b-pedat» ∧ (status → relation ∧ penalty)

def broader (status : Prop) (relation : Prop) := status → relation

theorem possibleCounterinstance (status : Prop) (relation : Prop) (penalty : Prop) : broader status relation ∧ ¬shared «rabbi-elazar-b-pedat» status relation penalty ↔ status ∧ relation ∧ ¬penalty := by
  unfold shared broader at *
  grind

theorem agreementLeavesOutcomesOpen (relation : Prop) (penalty : Prop) : relation → penalty → shared «rabbi-elazar-b-pedat» True relation penalty ∧ shared «rabbi-elazar-b-pedat» False relation penalty := by
  unfold shared at *
  grind

end Talmud.TwoSchoolsCommonLimit
