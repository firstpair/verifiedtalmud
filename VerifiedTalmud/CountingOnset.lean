import VerifiedTalmud.Catalog

namespace Talmud.CountingOnset
open Catalog

/- SOURCE: Nazir 18a:5–7.
MODELING: Hisda selects a reading for the stated seventh-day difference. Compare eligibility of a day in a resumed count after impurity, assuming all other conditions are satisfied. -/

def counts (p : Person) (day : Nat) :=
 (p=rabi ∧ (8≤day)) ∨ (p=«rabbi-yose-b-yehudah» ∧ (7≤day))

theorem contrast (day : Nat) : counts «rabbi-yose-b-yehudah» day ∧ ¬counts rabi day ↔ day=7 := by
  have ne : rabi ≠ «rabbi-yose-b-yehudah» := by decide
  unfold counts; grind

theorem intersection (day : Nat) : counts «rabbi-yose-b-yehudah» day ↔ counts rabi (day+1) := by
  have ne : rabi ≠ «rabbi-yose-b-yehudah» := by decide
  unfold counts; grind

end Talmud.CountingOnset
