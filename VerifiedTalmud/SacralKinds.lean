import VerifiedTalmud.Catalog

namespace Talmud.SacralKinds
open Catalog

/- SOURCE: Kiddushin 55a:6–7.
MODELING: The report of Meir applies deliberate deconsecration to both degrees. Compare the proposed narrower restriction to the more sacred category. -/

def sacralKinds (p : Person) (intent : Prop) (greater : Prop) (limited : Prop) := p=«rabbi-meir» ∧ (intent ∧ (limited → greater))

theorem criterion (intent : Prop) (greater : Prop) : sacralKinds «rabbi-meir» intent greater False ∧ ¬sacralKinds «rabbi-meir» intent greater True ↔ intent ∧ ¬greater := by
  unfold sacralKinds at *
  grind

theorem consequence (intent : Prop) (greater : Prop) : ¬sacralKinds «rabbi-meir» intent greater True ∧ ¬sacralKinds «rabbi-meir» intent greater False ↔ ¬intent := by
  unfold sacralKinds at *
  grind

end Talmud.SacralKinds
