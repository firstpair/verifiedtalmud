import VerifiedTalmud.Catalog

namespace Talmud.DistinctPersonsCount
open Catalog

/- SOURCE: Yevamot 92a:11.
MODELING: Generalize the Sages' concession about five distinct people in one lapse. Count one unit per distinct person for comparison with a single count and an event count. Require at least one person. -/

def rule (events : Nat) (persons : Nat) (units : Nat) := 0<persons ∧ persons≤events ∧ units=persons

theorem discriminatingRepetitions (events : Nat) (persons : Nat) (units : Nat) : rule events persons units → (1<units ∧ units<events ↔ 2≤persons ∧ persons<events) := by
  unfold rule at *
  grind

theorem fiveSeparateSubjects (events : Nat) (persons : Nat) (units : Nat) : rule events persons units → persons=5 → events=5 → units=events ∧ units-1=4 := by
  unfold rule at *
  grind

end Talmud.DistinctPersonsCount
