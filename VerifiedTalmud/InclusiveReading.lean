import VerifiedTalmud.Catalog

namespace Talmud.InclusiveReading
open Catalog

/- SOURCE: Niddah 33a:13.
MODELING: Model Rava's response as permitting distant pairs but excluding an inclusive expression from the general and particular rule. Compare a proximity requirement. -/

def response (p : Person) (inclusive : Prop) (applyRule : Prop) := p=rava ∧ (applyRule ↔ ¬inclusive)

def nearby (distant : Prop) (inclusive : Prop) (applyRule : Prop) := applyRule ↔ ¬inclusive ∧ ¬distant

theorem realDifference (distant : Prop) (inclusive : Prop) (applyRule : Prop) : response rava inclusive applyRule → (¬nearby distant inclusive applyRule ↔ distant ∧ ¬inclusive) := by
  unfold response nearby at *
  grind

theorem whyThisExampleCannotDecide (distant : Prop) (inclusive : Prop) : inclusive → response rava inclusive False ∧ nearby distant inclusive False := by
  unfold response nearby at *
  grind

end Talmud.InclusiveReading
