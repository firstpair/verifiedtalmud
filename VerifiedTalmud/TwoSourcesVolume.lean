import VerifiedTalmud.Catalog

namespace Talmud.TwoSourcesVolume
open Catalog

/- SOURCE: Sanhedrin 4a:14.
MODELING: Measure in integral subdivisions of a quarter log. Test only the dispute about combining amounts from two sources, holding the remaining conditions for tent impurity fixed. -/

def combined (p : Person) (first : Nat) (second : Nat) (quarter : Nat) := p=Person.akiva ∧ quarter≤first+second

def separate (first : Nat) (second : Nat) (quarter : Nat) := quarter≤first ∨ quarter≤second

theorem addedRange (first : Nat) (second : Nat) (quarter : Nat) : combined Person.akiva first second quarter ∧ ¬separate first second quarter ↔ first<quarter ∧ second<quarter ∧ quarter-first≤second := by
  unfold combined separate at *
  grind

theorem necessaryContributions (first : Nat) (second : Nat) (quarter : Nat) : combined Person.akiva first second quarter → ¬separate first second quarter → first>0 ∧ second>0 ∧ first+second<quarter+quarter := by
  unfold combined separate at *
  grind

end Talmud.TwoSourcesVolume
