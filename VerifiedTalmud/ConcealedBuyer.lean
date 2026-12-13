import VerifiedTalmud.Catalog

namespace Talmud.ConcealedBuyer
open Catalog

/- SOURCE: Arakhin 31b:18–19.
MODELING: Compare Hillel’s special deposit route to a direct-acceptance baseline. Rava’s separate two-hundred condition is not automatically governed by the ordinance. -/

def remedy (p : Person) (timely : Prop) (accepts : Prop) (deposited : Prop) := p=Person.hillel ∧ timely ∧ (accepts ∨ deposited)

def direct (timely : Prop) (accepts : Prop) := timely ∧ accepts

theorem addedRedemption (timely : Prop) (accepts : Prop) (deposited : Prop) : remedy Person.hillel timely accepts deposited ∧ ¬direct timely accepts ↔ timely ∧ deposited ∧ ¬accepts := by
  unfold remedy direct at *
  grind

theorem unchangedLimit (timely : Prop) (accepts : Prop) (deposited : Prop) : ¬deposited → (remedy Person.hillel timely accepts deposited ↔ direct timely accepts) := by
  unfold remedy direct at *
  grind

end Talmud.ConcealedBuyer
